module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import TruthMines.VacuumShrinkingEndContinuation.SeeleyExtension

/-!
# Periodic Reduced Einstein Wave System and Finite-Difference Existence (Stage IIIb)

Implements the local evolution half of **Proof III** (`Vacuum through the endpoint — Local
evolution, with a direct existence argument`):

1. **Section 1 — Prescribed Wave-Gauge Source and Exact Coordinate Reduced Einstein Identity**:
   * Defines the contracted Christoffel vector `contractedChristoffel4 g4`, the smooth
     `(2 * P_box)`-spatially periodic background source `prescribedGaugeVec4 g_bar`, the wave-gauge
     vector `waveGaugeVec4 g4 P`, its lowered `1`-form `waveGaugeCovec4 g4 P`, covariant derivative
     `covDeriv1Form4`, and the gauge-damped reduced Ricci tensor
     `reducedRicci4 g4 P z α β = ricci4 g4 z α β - (1/2)(∇_α C_β + ∇_β C_α)`.
   * Proves that on any open set where `SatisfiesEinsteinVacuum4 g_bar U` holds, `g_bar` solves
     both `waveGaugeVec4 g_bar (prescribedGaugeVec4 g_bar) = 0` and
     `reducedRicci4 g_bar (prescribedGaugeVec4 g_bar) = 0` identically.
   * Proves the exact coordinate cancellation of derivatives of the contracted connection
     (`reducedRicci4_eq_wave_plus_symLower`):
     `reducedRicci4 g4 P z α β = -(1/2) ∑_{μ, σ} (g4 z)⁻¹ μ σ * ∂_μ ∂_σ g4_{αβ}(z) + Q^{sym}_{αβ}`,
     where `reducedRicciSymLower4` is symmetric in `(α, β)` and polynomial in
     `(g4 z, (g4 z)⁻¹, ∂ g4(z), P z, ∂ P(z))`.
2. **Section 2 — Near-Minkowski Metric Ball and First-Order Symmetric Hyperbolic Matrices**:
   * Establishes uniform invertibility, inverse perturbation bound
     `∑_{μ, ν} |S⁻¹ μ ν - η μ ν| ≤ (5 / 4) * ∑_{μ, ν} |S μ ν - η μ ν|`, and full Lorentzian
     signature (`IsLorentzianMetric4`) on the near-Minkowski metric ball `∑ |S - η| ≤ 1 / 5`.
   * Constructs the `5 × 5` symmetric hyperbolic system `w = (g, p, q_0, q_1, q_2)` with symmetric
     time matrix `redWaveA0 G = diag(1, -G_inv 0 0, (G_inv (i+1) (j+1)))` satisfying
     `(1 / 2) ‖v‖² ≤ vᵀ (redWaveA0 G) v ≤ (3 / 2) ‖v‖²`, symmetric spatial matrices `redWaveAk G k`,
     and nonnegative quadratic conormal flux (`redWaveConormal_quad_nonneg`) by completing the square.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal Real ContDiff BoundedContinuousFunction

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Prescribed Wave-Gauge Vector and Exact Coordinate Reduced Einstein Identity -/

/-- Symmetrized part `(1 / 2) (G + Gᵀ)` of a `4 × 4` matrix `G`. -/
def symPart4 (G : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (1 / 2 : ℝ) * (G μ ν + G ν μ)

@[simp]
lemma symPart4_apply (G : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    symPart4 G μ ν = (1 / 2 : ℝ) * (G μ ν + G ν μ) := rfl

lemma symPart4_isSymm (G : Matrix (Fin 4) (Fin 4) ℝ) : (symPart4 G).IsSymm := by
  ext μ ν
  dsimp only [Matrix.transpose_apply, symPart4_apply]
  ring

lemma symPart4_eq_self {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm) :
    symPart4 G = G := by
  ext μ ν
  have h : G ν μ = G μ ν := hG.apply μ ν
  dsimp only [symPart4_apply]
  linarith

/-- Contracted Christoffel vector `Γ^λ(g)(z) = ∑_{a, b} (g(z)⁻¹)^{ab} Γ^λ_{ab}(g)(z)`. -/
def contractedChristoffel4 (g4 : Sym2Field4) (z : SpacetimePt4) (lam : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b * christoffel4 g4 z lam a b

/-- Prescribed smooth wave-gauge vector `P^λ(z) = Γ^λ(g_bar)(z)` of the periodic background `g_bar`. -/
def prescribedGaugeVec4 (g_bar : Sym2Field4) (z : SpacetimePt4) (lam : Fin 4) : ℝ :=
  contractedChristoffel4 g_bar z lam

/-- Wave-gauge vector `C^λ(g, P)(z) = Γ^λ(g)(z) - P^λ(z)`. -/
def waveGaugeVec4 (g4 : Sym2Field4) (P : SpacetimePt4 → Fin 4 → ℝ)
    (z : SpacetimePt4) (lam : Fin 4) : ℝ :=
  contractedChristoffel4 g4 z lam - P z lam

/-- Lowered wave-gauge `1`-form `C_ν(g, P)(z) = ∑_λ g_{νλ}(z) C^λ(g, P)(z)`. -/
def waveGaugeCovec4 (g4 : Sym2Field4) (P : SpacetimePt4 → Fin 4 → ℝ)
    (z : SpacetimePt4) (ν : Fin 4) : ℝ :=
  ∑ lam : Fin 4, g4 z ν lam * waveGaugeVec4 g4 P z lam

/-- Spacetime covariant derivative `(∇_α w_cov)_β = ∂_α (w_cov)_β - ∑_ρ Γ^ρ_{αβ} (w_cov)_ρ` of a `1`-form `w_cov`. -/
def covDeriv1Form4 (g4 : Sym2Field4) (w_cov : SpacetimePt4 → Fin 4 → ℝ)
    (z : SpacetimePt4) (α β : Fin 4) : ℝ :=
  pderivE4 α (fun q => w_cov q β) z - ∑ ρ : Fin 4, christoffel4 g4 z ρ α β * w_cov z ρ

/-- Gauge-damped reduced Ricci tensor `Ric(g)_{αβ} - ∇_{(α} C_{β)}`. -/
def reducedRicci4 (g4 : Sym2Field4) (P : SpacetimePt4 → Fin 4 → ℝ)
    (z : SpacetimePt4) (α β : Fin 4) : ℝ :=
  ricci4 g4 z α β -
    (1 / 2 : ℝ) *
      (covDeriv1Form4 g4 (waveGaugeCovec4 g4 P) z α β +
       covDeriv1Form4 g4 (waveGaugeCovec4 g4 P) z β α)

/-- Translation invariance of `pderivE4` under `q ↦ q + τ`. -/
lemma pderivE4_translate (a : Fin 4) (f : SpacetimePt4 → ℝ) (τ z : SpacetimePt4) :
    pderivE4 a (fun q => f (q + τ)) z = pderivE4 a f (z + τ) := by
  unfold pderivE4
  by_cases hf : DifferentiableAt ℝ f (z + τ)
  · have htr : HasFDerivAt (fun q : SpacetimePt4 => q + τ)
        (ContinuousLinearMap.id ℝ SpacetimePt4) z :=
      (hasFDerivAt_id z).add_const τ
    have hc : HasFDerivAt (fun q : SpacetimePt4 => f (q + τ))
        ((fderiv ℝ f (z + τ)).comp (ContinuousLinearMap.id ℝ SpacetimePt4)) z := by
      have h1 := HasFDerivAt.comp z hf.hasFDerivAt htr
      exact h1
    rw [hc.fderiv]; rfl
  · have hnot : ¬ DifferentiableAt ℝ (fun q => f (q + τ)) z := by
      intro hcomp
      have htr2 : DifferentiableAt ℝ (fun w : SpacetimePt4 => w - τ) (z + τ) :=
        differentiableAt_id.sub_const τ
      have hcomp' : DifferentiableAt ℝ (fun q => f (q + τ)) ((z + τ) - τ) := by
        rwa [add_sub_cancel_right]
      have h2 := DifferentiableAt.comp (z + τ) hcomp' htr2
      have hfn : ((fun q => f (q + τ)) ∘ fun w => w - τ) = f := by
        funext w; dsimp only [Function.comp_def]; rw [sub_add_cancel]
      rw [hfn] at h2
      exact hf h2
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hf]

/-- If `f : SpacetimePt4 → ℝ` is periodic with period vector `τ`, then so is `pderivE4 a f`. -/
lemma pderivE4_periodic_of_periodic {f : SpacetimePt4 → ℝ} {τ : SpacetimePt4}
    (hper : ∀ z : SpacetimePt4, f (z + τ) = f z) (a : Fin 4) (z : SpacetimePt4) :
    pderivE4 a f (z + τ) = pderivE4 a f z := by
  rw [← pderivE4_translate a f τ z]
  have hfn : (fun q => f (q + τ)) = f := funext hper
  rw [hfn]

/-- Global `C^∞` smoothness and `(2 * P_box)`-spatial periodicity of `prescribedGaugeVec4 g_bar`
and all of its partial derivatives when `g_bar` is `C^∞`, Lorentzian on `Set.univ`, and
`(2 * P_box)`-spatially periodic. -/
lemma prescribedGaugeVec4_smooth_and_periodic {g_bar : Sym2Field4} {P_box : ℝ}
    (hg_cd : ∀ μ ν : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => g_bar z μ ν))
    (hg_lor : IsLorentzianMetric4 g_bar Set.univ)
    (hg_per : ∀ (z : SpacetimePt4) (k : Fin 3),
      g_bar (z + (2 * P_box) • basisE4 (spatialIdx4 k)) = g_bar z) :
    (∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => prescribedGaugeVec4 g_bar z lam)) ∧
    (∀ (z : SpacetimePt4) (k : Fin 3) (lam : Fin 4),
      prescribedGaugeVec4 g_bar (z + (2 * P_box) • basisE4 (spatialIdx4 k)) lam =
        prescribedGaugeVec4 g_bar z lam) ∧
    (∀ (c : Fin 4) (z : SpacetimePt4) (k : Fin 3) (lam : Fin 4),
      pderivE4 c (fun q => prescribedGaugeVec4 g_bar q lam)
        (z + (2 * P_box) • basisE4 (spatialIdx4 k)) =
      pderivE4 c (fun q => prescribedGaugeVec4 g_bar q lam) z) := by
  have hinv_on : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (g_bar z)⁻¹ α β) Set.univ :=
    contDiffOn_inv_matrix4 (fun α β => (hg_cd α β).contDiffOn)
      fun z hz => ne_of_lt (hg_lor.det_neg z hz)
  have hinv_cd : ∀ α β : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (g_bar z)⁻¹ α β) :=
    fun α β => contDiffOn_univ.mp (hinv_on α β)
  have hdg_cd : ∀ c α β : Fin 4,
      ContDiff ℝ (⊤ : ℕ∞) (pderivE4 c (fun q => g_bar q α β)) := by
    intro c α β
    unfold pderivE4
    exact (ContinuousLinearMap.apply ℝ ℝ (basisE4 c)).contDiff.comp
      ((hg_cd α β).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hchr_cd : ∀ lam a b : Fin 4,
      ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => christoffel4 g_bar z lam a b) := by
    intro lam a b
    unfold christoffel4
    exact contDiff_const.mul (ContDiff.sum fun σ _ =>
      (hinv_cd lam σ).mul (((hdg_cd a b σ).add (hdg_cd b a σ)).sub (hdg_cd σ a b)))
  have hP_cd : ∀ lam : Fin 4,
      ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => prescribedGaugeVec4 g_bar z lam) := by
    intro lam
    dsimp only [prescribedGaugeVec4, contractedChristoffel4]
    exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => (hinv_cd a b).mul (hchr_cd lam a b)
  have hP_per : ∀ (z : SpacetimePt4) (k : Fin 3) (lam : Fin 4),
      prescribedGaugeVec4 g_bar (z + (2 * P_box) • basisE4 (spatialIdx4 k)) lam =
        prescribedGaugeVec4 g_bar z lam := by
    intro z k lam
    let τ : SpacetimePt4 := (2 * P_box) • basisE4 (spatialIdx4 k)
    have hdg_per : ∀ c α β : Fin 4,
        pderivE4 c (fun q => g_bar q α β) (z + τ) = pderivE4 c (fun q => g_bar q α β) z :=
      fun c α β => pderivE4_periodic_of_periodic (fun w => by
        exact congrFun (congrFun (hg_per w k) α) β) c z
    dsimp only [prescribedGaugeVec4, contractedChristoffel4, christoffel4]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hg_per z k]
    congr 2
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hdg_per a b σ, hdg_per b a σ, hdg_per σ a b]
  refine ⟨hP_cd, hP_per, fun c z k lam => ?_⟩
  exact pderivE4_periodic_of_periodic (fun w => hP_per w k lam) c z

/-- On any open set `U` where `g_bar` satisfies the Einstein vacuum equations, `g_bar` solves the
reduced Einstein system with `P = prescribedGaugeVec4 g_bar` and `waveGaugeVec4 = 0`. -/
lemma g_bar_solves_reducedRicci4_on_vacuum {g_bar : Sym2Field4} {U : Set SpacetimePt4}
    (hvac : SatisfiesEinsteinVacuum4 g_bar U) :
    (∀ z : SpacetimePt4, ∀ lam : Fin 4,
      waveGaugeVec4 g_bar (prescribedGaugeVec4 g_bar) z lam = 0) ∧
    (∀ z : SpacetimePt4, ∀ ν : Fin 4,
      waveGaugeCovec4 g_bar (prescribedGaugeVec4 g_bar) z ν = 0) ∧
    (∀ z ∈ U, ∀ α β : Fin 4,
      reducedRicci4 g_bar (prescribedGaugeVec4 g_bar) z α β = 0) := by
  have hC0 : ∀ z : SpacetimePt4, ∀ lam : Fin 4,
      waveGaugeVec4 g_bar (prescribedGaugeVec4 g_bar) z lam = 0 := by
    intro z lam
    dsimp only [waveGaugeVec4, prescribedGaugeVec4]
    exact sub_self _
  have hCcov0 : ∀ z : SpacetimePt4, ∀ ν : Fin 4,
      waveGaugeCovec4 g_bar (prescribedGaugeVec4 g_bar) z ν = 0 := by
    intro z ν
    dsimp only [waveGaugeCovec4]
    simp [hC0]
  refine ⟨hC0, hCcov0, fun z hz α β => ?_⟩
  have hcov0 : ∀ a b : Fin 4,
      covDeriv1Form4 g_bar (waveGaugeCovec4 g_bar (prescribedGaugeVec4 g_bar)) z a b = 0 := by
    intro a b
    dsimp only [covDeriv1Form4]
    have hfn : (fun q => waveGaugeCovec4 g_bar (prescribedGaugeVec4 g_bar) q b) = fun _ => 0 :=
      funext fun q => hCcov0 q b
    rw [hfn, pderivE4_const]
    simp [hCcov0]
  dsimp only [reducedRicci4]
  rw [hvac.ricci_eq_zero z hz α β, hcov0 α β, hcov0 β α]
  ring

/-! #### 1B. Algebraic 1-Jet Polynomials and Coordinate Cancellation of `∇_{(α} C_{β)}` -/

/-- Algebraic formula `-G_inv * dG_c * G_inv` for `∂_c (g⁻¹)^{ρσ}`. -/
def algInvDeriv4 (G_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (c ρ σ : Fin 4) : ℝ :=
  - ∑ τ : Fin 4, ∑ κ : Fin 4, G_inv ρ τ * dG c τ κ * G_inv κ σ

/-- Algebraic Christoffel symbol `Γ^ρ_{ab}(G_inv, dG)` evaluated on a 1-jet `(G_inv, dG)`. -/
def algChristoffel4 (G_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (ρ a b : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Fin 4, G_inv ρ σ * (dG a b σ + dG b a σ - dG σ a b)

/-- First-jet contribution `(1 / 2) ∑_σ (∂_c g^{ρσ}) (∂_a g_{bσ} + ∂_b g_{aσ} - ∂_σ g_{ab})`
to `∂_c Γ^ρ_{ab}`. -/
def algChristoffelDeriv1 (G_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (c ρ a b : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Fin 4,
    algInvDeriv4 G_inv dG c ρ σ * (dG a b σ + dG b a σ - dG σ a b)

/-- Algebraic lowered wave-gauge covector
`C_ν = (1 / 2) ∑_{a, b} G_inv^{ab} (dG_a b ν + dG_b a ν - dG_ν a b) - ∑_λ G_{νλ} P^λ`. -/
def algGaugeCovec4 (G G_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (P_val : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4,
      G_inv a b * (dG a b ν + dG b a ν - dG ν a b)) -
    ∑ lam : Fin 4, G ν lam * P_val lam

/-- First-jet contribution to `∂_μ C_ν`. -/
def algGaugeCovecDeriv1 (G G_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (P_val : Fin 4 → ℝ) (dP_val : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4,
      algInvDeriv4 G_inv dG μ a b * (dG a b ν + dG b a ν - dG ν a b)) -
    ∑ lam : Fin 4, (dG μ ν lam * P_val lam + G ν lam * dP_val μ lam)

/-- Raw algebraic lower-order polynomial `Q^{raw}_{αβ}(G, G_inv, dG, P, dP)` remaining in
`Ric(g)_{αβ} - (1 / 2) (∇_α C_β + ∇_β C_α)` after cancellation of second derivatives of the
contracted connection. -/
def reducedRicciRawLower4 (G G_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (P_val : Fin 4 → ℝ) (dP_val : Fin 4 → Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  (∑ μ : Fin 4,
    (algChristoffelDeriv1 G_inv dG μ μ β α - algChristoffelDeriv1 G_inv dG β μ μ α)) +
  (∑ μ : Fin 4, ∑ κ : Fin 4,
    (algChristoffel4 G_inv dG μ μ κ * algChristoffel4 G_inv dG κ β α -
     algChristoffel4 G_inv dG μ β κ * algChristoffel4 G_inv dG κ μ α)) -
  (1 / 2 : ℝ) *
    (algGaugeCovecDeriv1 G G_inv dG P_val dP_val α β +
     algGaugeCovecDeriv1 G G_inv dG P_val dP_val β α) +
  (1 / 2 : ℝ) * ∑ ρ : Fin 4,
    (algChristoffel4 G_inv dG ρ α β + algChristoffel4 G_inv dG ρ β α) *
      algGaugeCovec4 G G_inv dG P_val ρ

/-- Unconditionally symmetric lower-order polynomial
`Q^{sym}_{αβ} = (1 / 2) (Q^{raw}_{αβ} + Q^{raw}_{βα})`. -/
def reducedRicciSymLower4 (G G_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (P_val : Fin 4 → ℝ) (dP_val : Fin 4 → Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    (reducedRicciRawLower4 G G_inv dG P_val dP_val α β +
     reducedRicciRawLower4 G G_inv dG P_val dP_val β α)

lemma reducedRicciSymLower4_symm (G G_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (P_val : Fin 4 → ℝ) (dP_val : Fin 4 → Fin 4 → ℝ) (α β : Fin 4) :
    reducedRicciSymLower4 G G_inv dG P_val dP_val α β =
      reducedRicciSymLower4 G G_inv dG P_val dP_val β α := by
  dsimp only [reducedRicciSymLower4]
  ring

/-- When `G_inv` and all `dG c` (`c : Fin 4`) are symmetric `4 × 4` matrices, `reducedRicciRawLower4`
is already symmetric in `(α, β)` and coincides with `reducedRicciSymLower4`. -/
lemma reducedRicciRawLower4_symm_and_eq_sym
    {G G_inv : Matrix (Fin 4) (Fin 4) ℝ} {dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hGinv : G_inv.IsSymm) (hdG : ∀ c : Fin 4, (dG c).IsSymm)
    (P_val : Fin 4 → ℝ) (dP_val : Fin 4 → Fin 4 → ℝ) (α β : Fin 4) :
    reducedRicciRawLower4 G G_inv dG P_val dP_val α β =
      reducedRicciRawLower4 G G_inv dG P_val dP_val β α ∧
    reducedRicciSymLower4 G G_inv dG P_val dP_val α β =
      reducedRicciRawLower4 G G_inv dG P_val dP_val α β := by
  have hraw :
      reducedRicciRawLower4 G G_inv dG P_val dP_val α β =
        reducedRicciRawLower4 G G_inv dG P_val dP_val β α := by
    have hchr_sym : ∀ ρ a b : Fin 4,
        algChristoffel4 G_inv dG ρ a b = algChristoffel4 G_inv dG ρ b a := by
      intro ρ a b
      dsimp only [algChristoffel4]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hs : dG σ b a = dG σ a b := (hdG σ).apply a b
      rw [hs]; ring
    have h1 :
        ∑ μ : Fin 4, algChristoffelDeriv1 G_inv dG μ μ β α =
          ∑ μ : Fin 4, algChristoffelDeriv1 G_inv dG μ μ α β := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [algChristoffelDeriv1]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hs : dG σ β α = dG σ α β := (hdG σ).apply α β
      rw [hs]; ring
    have h2 :
        ∑ μ : Fin 4, algChristoffelDeriv1 G_inv dG β μ μ α =
          ∑ μ : Fin 4, algChristoffelDeriv1 G_inv dG α μ μ β := by
      have hid_sym : ∀ c μ σ : Fin 4,
          algInvDeriv4 G_inv dG c μ σ = algInvDeriv4 G_inv dG c σ μ := by
        intro c μ σ
        dsimp only [algInvDeriv4]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [hGinv.apply σ κ, hGinv.apply τ μ, (hdG c).apply κ τ]
        ring
      have htrace : ∀ c d : Fin 4,
          ∑ μ : Fin 4, algChristoffelDeriv1 G_inv dG c μ μ d =
            -(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4, ∑ κ : Fin 4,
              G_inv μ τ * G_inv κ σ * dG c τ κ * dG d μ σ := by
        intro c d
        have hskew :
            ∑ μ : Fin 4, ∑ σ : Fin 4,
              algInvDeriv4 G_inv dG c μ σ * (dG μ d σ - dG σ μ d) = 0 := by
          have hswap :
              ∑ μ : Fin 4, ∑ σ : Fin 4,
                algInvDeriv4 G_inv dG c μ σ * dG σ μ d =
              ∑ μ : Fin 4, ∑ σ : Fin 4,
                algInvDeriv4 G_inv dG c μ σ * dG μ d σ := by
            conv_lhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
            rw [hid_sym c σ μ, (hdG μ).apply d σ]
          simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
        have hexp :
            ∑ μ : Fin 4, algChristoffelDeriv1 G_inv dG c μ μ d =
              (1 / 2 : ℝ) *
                ((∑ μ : Fin 4, ∑ σ : Fin 4, algInvDeriv4 G_inv dG c μ σ * dG d μ σ) +
                 (∑ μ : Fin 4, ∑ σ : Fin 4,
                    algInvDeriv4 G_inv dG c μ σ * (dG μ d σ - dG σ μ d))) := by
          dsimp only [algChristoffelDeriv1]
          rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hexp, hskew, add_zero]
        dsimp only [algInvDeriv4]
        simp only [Fin.sum_univ_four]
        ring
      rw [htrace β α, htrace α β]
      congr 1
      simp only [Fin.sum_univ_four,
        hGinv.apply 0 1, hGinv.apply 0 2, hGinv.apply 0 3,
        hGinv.apply 1 2, hGinv.apply 1 3, hGinv.apply 2 3]
      ring
    have h3 :
        ∑ μ : Fin 4, ∑ κ : Fin 4,
          (algChristoffel4 G_inv dG μ μ κ * algChristoffel4 G_inv dG κ β α -
           algChristoffel4 G_inv dG μ β κ * algChristoffel4 G_inv dG κ μ α) =
        ∑ μ : Fin 4, ∑ κ : Fin 4,
          (algChristoffel4 G_inv dG μ μ κ * algChristoffel4 G_inv dG κ α β -
           algChristoffel4 G_inv dG μ α κ * algChristoffel4 G_inv dG κ μ β) := by
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun κ _ => ?_
        rw [hchr_sym κ β α]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun μ _ => ?_
        rw [hchr_sym μ β κ, hchr_sym κ μ α]
        ring
    have h4 :
        ∑ ρ : Fin 4,
          (algChristoffel4 G_inv dG ρ α β + algChristoffel4 G_inv dG ρ β α) *
            algGaugeCovec4 G G_inv dG P_val ρ =
        ∑ ρ : Fin 4,
          (algChristoffel4 G_inv dG ρ β α + algChristoffel4 G_inv dG ρ α β) *
            algGaugeCovec4 G G_inv dG P_val ρ :=
      Finset.sum_congr rfl fun ρ _ => by ring
    dsimp only [reducedRicciRawLower4]
    rw [Finset.sum_sub_distrib (f := fun μ => algChristoffelDeriv1 G_inv dG μ μ β α),
      Finset.sum_sub_distrib (f := fun μ => algChristoffelDeriv1 G_inv dG μ μ α β),
      h1, h2, h3, h4]
    ring
  refine ⟨hraw, ?_⟩
  dsimp only [reducedRicciSymLower4]
  rw [hraw]; ring

/-- Partial derivative formula `∂_c (M⁻¹)^{ρσ} = - ∑_{τ, κ} (M⁻¹)^{ρτ} (∂_c M_{τκ}) (M⁻¹)^{κσ}`
for any `C¹` nonsingular `4 × 4` matrix field `M` on an open set `U`. -/
lemma pderivE4_inv_matrix4_eq {U : Set SpacetimePt4} (hU : IsOpen U)
    {M : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun q => M q α β) U)
    (hdet : ∀ q ∈ U, IsUnit (M q).det)
    {z : SpacetimePt4} (hz : z ∈ U) (c ρ σ : Fin 4) :
    pderivE4 c (fun q => (M q)⁻¹ ρ σ) z =
      algInvDeriv4 (M z)⁻¹
        (fun a => Matrix.of fun μ ν => pderivE4 a (fun w => M w μ ν) z) c ρ σ := by
  have hinv_cd : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun q => (M q)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hM fun q hq => (hdet q hq).ne_zero
  have hM_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun q => M q α β) z :=
    fun α β => differentiableAt_of_contDiffOn hU (by decide) (hM α β) hz
  have hinv_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun q => (M q)⁻¹ α β) z :=
    fun α β => differentiableAt_of_contDiffOn hU (by decide) (hinv_cd α β) hz
  have hprod_deriv : ∀ τ : Fin 4,
      ∑ κ : Fin 4,
        (pderivE4 c (fun q => M q τ κ) z * (M z)⁻¹ κ σ +
         M z τ κ * pderivE4 c (fun q => (M q)⁻¹ κ σ) z) = 0 := by
    intro τ
    have hev : (fun q => ∑ κ : Fin 4, M q τ κ * (M q)⁻¹ κ σ) =ᶠ[nhds z]
        fun _ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) τ σ) := by
      filter_upwards [hU.mem_nhds hz] with q hq
      have hm := Matrix.mul_nonsing_inv (M q) (hdet q hq)
      simpa [Matrix.mul_apply] using congrFun (congrFun hm τ) σ
    have h0 : pderivE4 c (fun q => ∑ κ : Fin 4, M q τ κ * (M q)⁻¹ κ σ) z = 0 := by
      rw [pderivE4_eq_of_eventuallyEq c hev, pderivE4_const]
    rw [← h0, pderivE4_finset_sum Finset.univ
      (f := fun κ q => M q τ κ * (M q)⁻¹ κ σ)
      (fun κ _ => (hM_diff τ κ).mul (hinv_diff κ σ)) c]
    exact Finset.sum_congr rfl fun κ _ => (pderivE4_mul (hM_diff τ κ) (hinv_diff κ σ) c).symm
  have hsum0 :
      ∑ τ : Fin 4, (M z)⁻¹ ρ τ *
        (∑ κ : Fin 4,
          (pderivE4 c (fun q => M q τ κ) z * (M z)⁻¹ κ σ +
           M z τ κ * pderivE4 c (fun q => (M q)⁻¹ κ σ) z)) = 0 := by
    simp_rw [hprod_deriv, mul_zero, Finset.sum_const_zero]
  have hleft_inv := Matrix.nonsing_inv_mul (M z) (hdet z hz)
  have hdelta : ∀ κ : Fin 4,
      (∑ τ : Fin 4, (M z)⁻¹ ρ τ * M z τ κ) = if ρ = κ then 1 else 0 :=
    fun κ => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hleft_inv ρ) κ
  have hsplit :
      ∑ τ : Fin 4, (M z)⁻¹ ρ τ *
        (∑ κ : Fin 4,
          (pderivE4 c (fun q => M q τ κ) z * (M z)⁻¹ κ σ +
           M z τ κ * pderivE4 c (fun q => (M q)⁻¹ κ σ) z)) =
      (∑ τ : Fin 4, ∑ κ : Fin 4,
        (M z)⁻¹ ρ τ * pderivE4 c (fun q => M q τ κ) z * (M z)⁻¹ κ σ) +
      pderivE4 c (fun q => (M q)⁻¹ ρ σ) z := by
    calc ∑ τ : Fin 4, (M z)⁻¹ ρ τ *
          (∑ κ : Fin 4,
            (pderivE4 c (fun q => M q τ κ) z * (M z)⁻¹ κ σ +
             M z τ κ * pderivE4 c (fun q => (M q)⁻¹ κ σ) z))
        = (∑ τ : Fin 4, ∑ κ : Fin 4,
            (M z)⁻¹ ρ τ * pderivE4 c (fun q => M q τ κ) z * (M z)⁻¹ κ σ) +
          ∑ κ : Fin 4, (∑ τ : Fin 4, (M z)⁻¹ ρ τ * M z τ κ) *
            pderivE4 c (fun q => (M q)⁻¹ κ σ) z := by
          simp only [Fin.sum_univ_four]
          ring
      _ = (∑ τ : Fin 4, ∑ κ : Fin 4,
            (M z)⁻¹ ρ τ * pderivE4 c (fun q => M q τ κ) z * (M z)⁻¹ κ σ) +
          pderivE4 c (fun q => (M q)⁻¹ ρ σ) z := by
          congr 1
          simp_rw [hdelta]
          simp
  rw [hsplit] at hsum0
  dsimp only [algInvDeriv4, Matrix.of_apply]
  linarith

/-- **Exact Coordinate Cancellation Identity for the Reduced Ricci Tensor
(`reducedRicci4_eq_wave_plus_symLower`)**:
For any `C²` symmetric nonsingular metric `g4` on an open set `U ⊆ SpacetimePt4` and any `C¹`
prescribed vector field `P` on `U`, derivatives of the contracted connection cancel identically in
`reducedRicci4 g4 P z α β`, leaving `-(1 / 2) ∑_{μ, σ} (g4 z)⁻¹ μ σ * ∂_μ ∂_σ g4_{αβ}(z)` plus the
symmetric 1-jet polynomial `reducedRicciSymLower4`. -/
theorem reducedRicci4_eq_wave_plus_symLower {U : Set SpacetimePt4} (hU : IsOpen U)
    {g4 : Sym2Field4} {P : SpacetimePt4 → Fin 4 → ℝ}
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun q => g4 q α β) U)
    (hsym : ∀ q ∈ U, (g4 q).IsSymm)
    (hdet : ∀ q ∈ U, IsUnit (g4 q).det)
    (hP : ∀ lam : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun q => P q lam) U)
    {z : SpacetimePt4} (hz : z ∈ U) (α β : Fin 4) :
    let dG : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun a => Matrix.of fun μ ν => pderivE4 a (fun w => g4 w μ ν) z
    let dP : Fin 4 → Fin 4 → ℝ :=
      fun a lam => pderivE4 a (fun w => P w lam) z
    reducedRicci4 g4 P z α β =
      -(1 / 2 : ℝ) *
        (∑ μ : Fin 4, ∑ σ : Fin 4,
          (g4 z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (fun w => g4 w α β)) z) +
      reducedRicciSymLower4 (g4 z) (g4 z)⁻¹ dG (P z) dP α β := by
  intro dG dP
  have hg1 : ∀ a b : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun q => g4 q a b) U :=
    fun a b => (hg4 a b).of_le (by decide)
  have hinv1 : ∀ a b : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun q => (g4 q)⁻¹ a b) U :=
    contDiffOn_inv_matrix4 hg1 fun q hq => (hdet q hq).ne_zero
  have hdg1 : ∀ c a b : Fin 4, ContDiffOn ℝ (1 : ℕ) (pderivE4 c (fun w => g4 w a b)) U :=
    fun c a b => contDiffOn_pderivE4 hU (n := 1) (hg4 a b) c
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => g4 q a b) z :=
    fun a b => differentiableAt_of_contDiffOn hU (by decide) (hg1 a b) hz
  have hinv_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b) z :=
    fun a b => differentiableAt_of_contDiffOn hU (by decide) (hinv1 a b) hz
  have hdg_diff : ∀ c a b : Fin 4, DifferentiableAt ℝ (pderivE4 c (fun w => g4 w a b)) z :=
    fun c a b => differentiableAt_of_contDiffOn hU (by decide) (hdg1 c a b) hz
  have hP_diff : ∀ lam : Fin 4, DifferentiableAt ℝ (fun q => P q lam) z :=
    fun lam => differentiableAt_of_contDiffOn hU (by decide) (hP lam) hz
  have hGinv_sym : (g4 z)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hsym z hz).eq]
  have hdG_sym : ∀ c : Fin 4, (dG c).IsSymm := by
    intro c; ext μ ν
    dsimp only [Matrix.transpose_apply, dG, Matrix.of_apply]
    have hev : (fun w => g4 w ν μ) =ᶠ[nhds z] (fun w => g4 w μ ν) := by
      filter_upwards [hU.mem_nhds hz] with w hw using (hsym w hw).apply μ ν
    exact pderivE4_eq_of_eventuallyEq c hev
  -- Symmetry of second derivatives `∂_c ∂_d g_{μν} = ∂_d ∂_c g_{νμ}` at `z`.
  have hg_cd2 : ∀ μ ν : Fin 4, ContDiffAt ℝ (2 : ℕ) (fun w => g4 w μ ν) z :=
    fun μ ν => (hg4 μ ν).contDiffAt (hU.mem_nhds hz)
  have hd2_comm : ∀ c d μ ν : Fin 4,
      pderivE4 c (pderivE4 d (fun w => g4 w μ ν)) z =
        pderivE4 d (pderivE4 c (fun w => g4 w μ ν)) z :=
    fun c d μ ν => pderivE4_comm (hg_cd2 μ ν) c d
  have hd2_symm_entry : ∀ c d μ ν : Fin 4,
      pderivE4 c (pderivE4 d (fun w => g4 w ν μ)) z =
        pderivE4 c (pderivE4 d (fun w => g4 w μ ν)) z := by
    intro c d μ ν
    have hev : pderivE4 d (fun w => g4 w ν μ) =ᶠ[nhds z] pderivE4 d (fun w => g4 w μ ν) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hev2 : (fun y => g4 y ν μ) =ᶠ[nhds w] (fun y => g4 y μ ν) := by
        filter_upwards [hU.mem_nhds hw] with y hy using (hsym y hy).apply μ ν
      exact pderivE4_eq_of_eventuallyEq d hev2
    exact pderivE4_eq_of_eventuallyEq c hev
  -- Expand `∂_c Γ^ρ_{ab}(z)`.
  have hchr_val : ∀ ρ a b : Fin 4, christoffel4 g4 z ρ a b = algChristoffel4 (g4 z)⁻¹ dG ρ a b :=
    fun _ _ _ => rfl
  have hchr_deriv : ∀ c ρ a b : Fin 4,
      pderivE4 c (fun q => christoffel4 g4 q ρ a b) z =
        algChristoffelDeriv1 (g4 z)⁻¹ dG c ρ a b +
        (1 / 2 : ℝ) * ∑ σ : Fin 4, (g4 z)⁻¹ ρ σ *
          (pderivE4 c (pderivE4 a (fun w => g4 w b σ)) z +
           pderivE4 c (pderivE4 b (fun w => g4 w a σ)) z -
           pderivE4 c (pderivE4 σ (fun w => g4 w a b)) z) := by
    intro c ρ a b
    unfold christoffel4
    rw [pderivE4_const_mul,
      pderivE4_finset_sum Finset.univ
        (f := fun σ q => (g4 q)⁻¹ ρ σ *
          (pderivE4 a (fun w => g4 w b σ) q +
           pderivE4 b (fun w => g4 w a σ) q -
           pderivE4 σ (fun w => g4 w a b) q))
        (fun σ _ => (hinv_diff ρ σ).mul
          (((hdg_diff a b σ).add (hdg_diff b a σ)).sub (hdg_diff σ a b))) c]
    have hsum :
        (∑ σ : Fin 4,
          pderivE4 c (fun q => (g4 q)⁻¹ ρ σ *
            (pderivE4 a (fun w => g4 w b σ) q +
             pderivE4 b (fun w => g4 w a σ) q -
             pderivE4 σ (fun w => g4 w a b) q)) z) =
        (∑ σ : Fin 4,
          algInvDeriv4 (g4 z)⁻¹ dG c ρ σ * (dG a b σ + dG b a σ - dG σ a b)) +
        ∑ σ : Fin 4, (g4 z)⁻¹ ρ σ *
          (pderivE4 c (pderivE4 a (fun w => g4 w b σ)) z +
           pderivE4 c (pderivE4 b (fun w => g4 w a σ)) z -
           pderivE4 c (pderivE4 σ (fun w => g4 w a b)) z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderivE4_mul (hinv_diff ρ σ)
        (((hdg_diff a b σ).fun_add (hdg_diff b a σ)).fun_sub (hdg_diff σ a b)) c,
        pderivE4_inv_matrix4_eq hU hg1 hdet hz c ρ σ,
        pderivE4_sub ((hdg_diff a b σ).fun_add (hdg_diff b a σ)) (hdg_diff σ a b) c,
        pderivE4_add (hdg_diff a b σ) (hdg_diff b a σ) c]
      rfl
    rw [hsum]
    dsimp only [algChristoffelDeriv1]
    ring
  -- Pointwise equality `waveGaugeCovec4 g4 P q ν = algGaugeCovec4 ...` on `U` and its derivative at `z`.
  have hCcov_on_U : ∀ q ∈ U, ∀ ν : Fin 4,
      waveGaugeCovec4 g4 P q ν =
        (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4,
            (g4 q)⁻¹ a b *
              (pderivE4 a (fun w => g4 w b ν) q +
               pderivE4 b (fun w => g4 w a ν) q -
               pderivE4 ν (fun w => g4 w a b) q)) -
          ∑ lam : Fin 4, g4 q ν lam * P q lam := by
    intro q hq ν
    have hmul := Matrix.mul_nonsing_inv (g4 q) (hdet q hq)
    have hdelta : ∀ σ : Fin 4,
        (∑ lam : Fin 4, g4 q ν lam * (g4 q)⁻¹ lam σ) = if ν = σ then 1 else 0 :=
      fun σ => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul ν) σ
    have hsplit_C : waveGaugeCovec4 g4 P q ν =
        (∑ lam : Fin 4, g4 q ν lam * contractedChristoffel4 g4 q lam) -
        ∑ lam : Fin 4, g4 q ν lam * P q lam := by
      dsimp only [waveGaugeCovec4, waveGaugeVec4]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit_C]
    congr 1
    dsimp only [contractedChristoffel4, christoffel4]
    calc ∑ lam : Fin 4, g4 q ν lam *
          (∑ a : Fin 4, ∑ b : Fin 4, (g4 q)⁻¹ a b *
            ((1 / 2 : ℝ) * ∑ σ : Fin 4, (g4 q)⁻¹ lam σ *
              (pderivE4 a (fun w => g4 w b σ) q +
               pderivE4 b (fun w => g4 w a σ) q -
               pderivE4 σ (fun w => g4 w a b) q)))
        = (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, (g4 q)⁻¹ a b *
            ∑ σ : Fin 4, (∑ lam : Fin 4, g4 q ν lam * (g4 q)⁻¹ lam σ) *
              (pderivE4 a (fun w => g4 w b σ) q +
               pderivE4 b (fun w => g4 w a σ) q -
               pderivE4 σ (fun w => g4 w a b) q) := by
          simp only [Fin.sum_univ_four]
          ring
      _ = (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, (g4 q)⁻¹ a b *
            (pderivE4 a (fun w => g4 w b ν) q +
             pderivE4 b (fun w => g4 w a ν) q -
             pderivE4 ν (fun w => g4 w a b) q) := by
          congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          congr 1
          simp_rw [hdelta]
          simp
  have hCcov_val : ∀ ν : Fin 4,
      waveGaugeCovec4 g4 P z ν = algGaugeCovec4 (g4 z) (g4 z)⁻¹ dG (P z) ν :=
    fun ν => hCcov_on_U z hz ν
  have hCcov_deriv : ∀ μ ν : Fin 4,
      pderivE4 μ (fun q => waveGaugeCovec4 g4 P q ν) z =
        algGaugeCovecDeriv1 (g4 z) (g4 z)⁻¹ dG (P z) dP μ ν +
        (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b *
          (pderivE4 μ (pderivE4 a (fun w => g4 w b ν)) z +
           pderivE4 μ (pderivE4 b (fun w => g4 w a ν)) z -
           pderivE4 μ (pderivE4 ν (fun w => g4 w a b)) z) := by
    intro μ ν
    have hev : (fun q => waveGaugeCovec4 g4 P q ν) =ᶠ[nhds z]
        fun q =>
          (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4,
              (g4 q)⁻¹ a b *
                (pderivE4 a (fun w => g4 w b ν) q +
                 pderivE4 b (fun w => g4 w a ν) q -
                 pderivE4 ν (fun w => g4 w a b) q)) -
            ∑ lam : Fin 4, g4 q ν lam * P q lam := by
      filter_upwards [hU.mem_nhds hz] with q hq using hCcov_on_U q hq ν
    rw [pderivE4_eq_of_eventuallyEq μ hev]
    have hd_first : DifferentiableAt ℝ
        (fun q => (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
          (g4 q)⁻¹ a b *
            (pderivE4 a (fun w => g4 w b ν) q +
             pderivE4 b (fun w => g4 w a ν) q -
             pderivE4 ν (fun w => g4 w a b) q)) z :=
      (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        (hinv_diff a b).mul (((hdg_diff a b ν).add (hdg_diff b a ν)).sub (hdg_diff ν a b))).const_mul _
    have hd_second : DifferentiableAt ℝ (fun q => ∑ lam : Fin 4, g4 q ν lam * P q lam) z :=
      DifferentiableAt.fun_sum fun lam _ => (hg_diff ν lam).mul (hP_diff lam)
    rw [pderivE4_sub hd_first hd_second μ, pderivE4_const_mul,
      pderivE4_finset_sum Finset.univ
        (f := fun a q => ∑ b : Fin 4, (g4 q)⁻¹ a b *
          (pderivE4 a (fun w => g4 w b ν) q +
           pderivE4 b (fun w => g4 w a ν) q -
           pderivE4 ν (fun w => g4 w a b) q))
        (fun a _ => DifferentiableAt.fun_sum fun b _ =>
          (hinv_diff a b).mul (((hdg_diff a b ν).add (hdg_diff b a ν)).sub (hdg_diff ν a b))) μ,
      pderivE4_finset_sum Finset.univ
        (f := fun lam q => g4 q ν lam * P q lam)
        (fun lam _ => (hg_diff ν lam).mul (hP_diff lam)) μ]
    have h1 :
        (∑ a : Fin 4,
          pderivE4 μ (fun q => ∑ b : Fin 4, (g4 q)⁻¹ a b *
            (pderivE4 a (fun w => g4 w b ν) q +
             pderivE4 b (fun w => g4 w a ν) q -
             pderivE4 ν (fun w => g4 w a b) q)) z) =
        (∑ a : Fin 4, ∑ b : Fin 4,
          algInvDeriv4 (g4 z)⁻¹ dG μ a b * (dG a b ν + dG b a ν - dG ν a b)) +
        ∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b *
          (pderivE4 μ (pderivE4 a (fun w => g4 w b ν)) z +
           pderivE4 μ (pderivE4 b (fun w => g4 w a ν)) z -
           pderivE4 μ (pderivE4 ν (fun w => g4 w a b)) z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pderivE4_finset_sum Finset.univ
        (f := fun b q => (g4 q)⁻¹ a b *
          (pderivE4 a (fun w => g4 w b ν) q +
           pderivE4 b (fun w => g4 w a ν) q -
           pderivE4 ν (fun w => g4 w a b) q))
        (fun b _ => (hinv_diff a b).mul
          (((hdg_diff a b ν).add (hdg_diff b a ν)).sub (hdg_diff ν a b))) μ,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pderivE4_mul (hinv_diff a b)
        (((hdg_diff a b ν).fun_add (hdg_diff b a ν)).fun_sub (hdg_diff ν a b)) μ,
        pderivE4_inv_matrix4_eq hU hg1 hdet hz μ a b,
        pderivE4_sub ((hdg_diff a b ν).fun_add (hdg_diff b a ν)) (hdg_diff ν a b) μ,
        pderivE4_add (hdg_diff a b ν) (hdg_diff b a ν) μ]
      rfl
    have h2 :
        (∑ lam : Fin 4, pderivE4 μ (fun q => g4 q ν lam * P q lam) z) =
        ∑ lam : Fin 4, (dG μ ν lam * P z lam + g4 z ν lam * dP μ lam) :=
      Finset.sum_congr rfl fun lam _ => pderivE4_mul (hg_diff ν lam) (hP_diff lam) μ
    rw [h1, h2]
    dsimp only [algGaugeCovecDeriv1]
    ring
  -- Combine `ricci4` and `covDeriv1Form4` and cancel all off-diagonal second derivatives.
  rw [(reducedRicciRawLower4_symm_and_eq_sym hGinv_sym hdG_sym (P z) dP α β).2]
  dsimp only [reducedRicci4, ricci4, riemann4, covDeriv1Form4]
  simp_rw [hchr_deriv, hchr_val, hCcov_deriv, hCcov_val]
  -- Isolate the cancellation of second-derivative sums.
  suffices hcancel2 :
      (∑ μ : Fin 4,
        ((1 / 2 : ℝ) * (∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
            (pderivE4 μ (pderivE4 β (fun w => g4 w α σ)) z +
             pderivE4 μ (pderivE4 α (fun w => g4 w β σ)) z -
             pderivE4 μ (pderivE4 σ (fun w => g4 w β α)) z)) -
         (1 / 2 : ℝ) * (∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
            (pderivE4 β (pderivE4 μ (fun w => g4 w α σ)) z +
             pderivE4 β (pderivE4 α (fun w => g4 w μ σ)) z -
             pderivE4 β (pderivE4 σ (fun w => g4 w μ α)) z)))) -
      (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b *
            (pderivE4 α (pderivE4 a (fun w => g4 w b β)) z +
             pderivE4 α (pderivE4 b (fun w => g4 w a β)) z -
             pderivE4 α (pderivE4 β (fun w => g4 w a b)) z)) +
         (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b *
            (pderivE4 β (pderivE4 a (fun w => g4 w b α)) z +
             pderivE4 β (pderivE4 b (fun w => g4 w a α)) z -
             pderivE4 β (pderivE4 α (fun w => g4 w a b)) z))) =
      -(1 / 2 : ℝ) *
        ∑ μ : Fin 4, ∑ σ : Fin 4,
          (g4 z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (fun w => g4 w α β)) z by
    dsimp only [reducedRicciRawLower4]
    have hlin :=
      show (∑ μ : Fin 4,
        ((algChristoffelDeriv1 (g4 z)⁻¹ dG μ μ β α +
          (1 / 2 : ℝ) * ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
            (pderivE4 μ (pderivE4 β (fun w => g4 w α σ)) z +
             pderivE4 μ (pderivE4 α (fun w => g4 w β σ)) z -
             pderivE4 μ (pderivE4 σ (fun w => g4 w β α)) z)) -
         (algChristoffelDeriv1 (g4 z)⁻¹ dG β μ μ α +
          (1 / 2 : ℝ) * ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
            (pderivE4 β (pderivE4 μ (fun w => g4 w α σ)) z +
             pderivE4 β (pderivE4 α (fun w => g4 w μ σ)) z -
             pderivE4 β (pderivE4 σ (fun w => g4 w μ α)) z)) +
         ∑ κ : Fin 4,
           (algChristoffel4 (g4 z)⁻¹ dG μ μ κ * algChristoffel4 (g4 z)⁻¹ dG κ β α -
            algChristoffel4 (g4 z)⁻¹ dG μ β κ * algChristoffel4 (g4 z)⁻¹ dG κ μ α))) =
        (∑ μ : Fin 4,
          (algChristoffelDeriv1 (g4 z)⁻¹ dG μ μ β α - algChristoffelDeriv1 (g4 z)⁻¹ dG β μ μ α)) +
        (∑ μ : Fin 4,
          ((1 / 2 : ℝ) * (∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
              (pderivE4 μ (pderivE4 β (fun w => g4 w α σ)) z +
               pderivE4 μ (pderivE4 α (fun w => g4 w β σ)) z -
               pderivE4 μ (pderivE4 σ (fun w => g4 w β α)) z)) -
           (1 / 2 : ℝ) * (∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
              (pderivE4 β (pderivE4 μ (fun w => g4 w α σ)) z +
               pderivE4 β (pderivE4 α (fun w => g4 w μ σ)) z -
               pderivE4 β (pderivE4 σ (fun w => g4 w μ α)) z)))) +
        (∑ μ : Fin 4, ∑ κ : Fin 4,
          (algChristoffel4 (g4 z)⁻¹ dG μ μ κ * algChristoffel4 (g4 z)⁻¹ dG κ β α -
           algChristoffel4 (g4 z)⁻¹ dG μ β κ * algChristoffel4 (g4 z)⁻¹ dG κ μ α)) by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ => by ring
    have hcov_comb :
        (∑ ρ : Fin 4, algChristoffel4 (g4 z)⁻¹ dG ρ α β *
          algGaugeCovec4 (g4 z) (g4 z)⁻¹ dG (P z) ρ) +
        (∑ ρ : Fin 4, algChristoffel4 (g4 z)⁻¹ dG ρ β α *
          algGaugeCovec4 (g4 z) (g4 z)⁻¹ dG (P z) ρ) =
        ∑ ρ : Fin 4,
          (algChristoffel4 (g4 z)⁻¹ dG ρ α β + algChristoffel4 (g4 z)⁻¹ dG ρ β α) *
            algGaugeCovec4 (g4 z) (g4 z)⁻¹ dG (P z) ρ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    linarith [hcancel2, hlin, hcov_comb]
  -- Evaluate each of the 4 second-derivative sums in terms of canonical second partials.
  have hS_tr :
      (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
        (pderivE4 β (pderivE4 μ (fun w => g4 w α σ)) z -
         pderivE4 β (pderivE4 σ (fun w => g4 w μ α)) z)) = 0 := by
    have hswap :
        (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 β (pderivE4 σ (fun w => g4 w μ α)) z) =
        ∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 β (pderivE4 μ (fun w => g4 w α σ)) z := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [hGinv_sym.apply μ σ, hd2_symm_entry β μ α σ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  have hC_sym : ∀ γ δ : Fin 4,
      (∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b *
        (pderivE4 γ (pderivE4 a (fun w => g4 w b δ)) z +
         pderivE4 γ (pderivE4 b (fun w => g4 w a δ)) z -
         pderivE4 γ (pderivE4 δ (fun w => g4 w a b)) z)) =
      2 * (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
            pderivE4 μ (pderivE4 γ (fun w => g4 w δ σ)) z) -
        ∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 γ (pderivE4 δ (fun w => g4 w μ σ)) z := by
    intro γ δ
    have hb_eq :
        (∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b *
          pderivE4 γ (pderivE4 b (fun w => g4 w a δ)) z) =
        ∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b *
          pderivE4 γ (pderivE4 a (fun w => g4 w b δ)) z := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hGinv_sym.apply a b]
    have ha_comm :
        (∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b *
          pderivE4 γ (pderivE4 a (fun w => g4 w b δ)) z) =
        ∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 μ (pderivE4 γ (fun w => g4 w δ σ)) z :=
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => by
        rw [hd2_comm γ μ (σ) δ, hd2_symm_entry μ γ δ σ]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hb_eq, ha_comm]
    ring
  rw [hC_sym α β, hC_sym β α]
  have hba_eq :
      (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
        pderivE4 α (pderivE4 β (fun w => g4 w μ σ)) z) =
      ∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
        pderivE4 β (pderivE4 α (fun w => g4 w μ σ)) z :=
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => by
      rw [hd2_comm α β μ σ]
  have hdiag_eq :
      (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
        pderivE4 μ (pderivE4 σ (fun w => g4 w β α)) z) =
      ∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
        pderivE4 μ (pderivE4 σ (fun w => g4 w α β)) z :=
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => by
      rw [hd2_symm_entry μ σ α β]
  have hric_split :
      (∑ μ : Fin 4,
        ((1 / 2 : ℝ) * (∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
            (pderivE4 μ (pderivE4 β (fun w => g4 w α σ)) z +
             pderivE4 μ (pderivE4 α (fun w => g4 w β σ)) z -
             pderivE4 μ (pderivE4 σ (fun w => g4 w β α)) z)) -
         (1 / 2 : ℝ) * (∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
            (pderivE4 β (pderivE4 μ (fun w => g4 w α σ)) z +
             pderivE4 β (pderivE4 α (fun w => g4 w μ σ)) z -
             pderivE4 β (pderivE4 σ (fun w => g4 w μ α)) z)))) =
      (1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 μ (pderivE4 β (fun w => g4 w α σ)) z) +
      (1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 μ (pderivE4 α (fun w => g4 w β σ)) z) -
      (1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 μ (pderivE4 σ (fun w => g4 w α β)) z) -
      (1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 β (pderivE4 α (fun w => g4 w μ σ)) z) -
      (1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          (pderivE4 β (pderivE4 μ (fun w => g4 w α σ)) z -
           pderivE4 β (pderivE4 σ (fun w => g4 w μ α)) z)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hA :
        (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          (pderivE4 μ (pderivE4 β (fun w => g4 w α σ)) z +
           pderivE4 μ (pderivE4 α (fun w => g4 w β σ)) z -
           pderivE4 μ (pderivE4 σ (fun w => g4 w β α)) z)) =
        (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 μ (pderivE4 β (fun w => g4 w α σ)) z) +
        (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 μ (pderivE4 α (fun w => g4 w β σ)) z) -
        (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 μ (pderivE4 σ (fun w => g4 w α β)) z) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hdiag_eq]
    have hB :
        (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          (pderivE4 β (pderivE4 μ (fun w => g4 w α σ)) z +
           pderivE4 β (pderivE4 α (fun w => g4 w μ σ)) z -
           pderivE4 β (pderivE4 σ (fun w => g4 w μ α)) z)) =
        (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          pderivE4 β (pderivE4 α (fun w => g4 w μ σ)) z) +
        (∑ μ : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ μ σ *
          (pderivE4 β (pderivE4 μ (fun w => g4 w α σ)) z -
           pderivE4 β (pderivE4 σ (fun w => g4 w μ α)) z)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hA, hB]
    ring
  rw [hric_split, hS_tr, hba_eq]
  ring

/-! ### 2. Near-Minkowski Metric Ball and `5 × 5` Symmetric Hyperbolic Matrices -/

/-- Entrywise `ℓ¹` matrix norm `∑_{μ, ν} |M_{μν}|` on `4 × 4` matrices. -/
def matL1Norm4 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, |M μ ν|

lemma matL1Norm4_nonneg (M : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ matL1Norm4 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_entry_le_matL1Norm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    |M μ ν| ≤ matL1Norm4 M := by
  have h1 : |M μ ν| ≤ ∑ ν' : Fin 4, |M μ ν'| :=
    Finset.single_le_sum (f := fun ν' => |M μ ν'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
  have h2 : ∑ ν' : Fin 4, |M μ ν'| ≤ matL1Norm4 M :=
    Finset.single_le_sum (f := fun μ' => ∑ ν' : Fin 4, |M μ' ν'|)
      (fun μ' _ => Finset.sum_nonneg fun ν' _ => abs_nonneg (M μ' ν')) (Finset.mem_univ μ)
  exact le_trans h1 h2

lemma matL1Norm4_add_le (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    matL1Norm4 (X + Y) ≤ matL1Norm4 X + matL1Norm4 Y := by
  dsimp only [matL1Norm4, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ν _ => abs_add_le _ _

lemma matL1Norm4_mul_le (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    matL1Norm4 (X * Y) ≤ matL1Norm4 X * matL1Norm4 Y := by
  calc ∑ μ : Fin 4, ∑ ν : Fin 4, |(X * Y) μ ν|
      ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, |X μ κ| * |Y κ ν| := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        dsimp only [Matrix.mul_apply]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun κ _ => by rw [abs_mul])
    _ = ∑ μ : Fin 4, ∑ κ : Fin 4, |X μ κ| * (∑ ν : Fin 4, |Y κ ν|) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun κ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ μ : Fin 4, ∑ κ : Fin 4, |X μ κ| * matL1Norm4 Y := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun κ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun κ' => ∑ ν' : Fin 4, |Y κ' ν'|)
          (fun κ' _ => Finset.sum_nonneg fun ν' _ => abs_nonneg (Y κ' ν'))
          (Finset.mem_univ κ)
    _ = matL1Norm4 X * matL1Norm4 Y := by
        dsimp only [matL1Norm4]
        simp only [← Finset.sum_mul]

/-- Constant `4 × 4` Minkowski matrix `η = diag(-1, 1, 1, 1)`. -/
def etaMat4 : Matrix (Fin 4) (Fin 4) ℝ := minkowskiMetric4 0

lemma etaMat4_mul_self : etaMat4 * etaMat4 = 1 := by
  ext μ ν
  dsimp only [etaMat4, minkowskiMetric4]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h1 h2 <;> simp_all

lemma etaMat4_det : etaMat4.det = -1 := by
  dsimp only [etaMat4, minkowskiMetric4]
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- Quantitative invertibility, inverse perturbation bound
`matL1Norm4 (S⁻¹ - etaMat4) ≤ (5 / 4) * matL1Norm4 (S - etaMat4)`, and negative determinant
`S.det < 0` for every `4 × 4` matrix `S` within `matL1Norm4 (S - etaMat4) ≤ 1 / 5`. -/
lemma near_etaMat4_invertible_and_inv_bound {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hnear : matL1Norm4 (S - etaMat4) ≤ 1 / 5) :
    IsUnit S.det ∧
    S.det < 0 ∧
    matL1Norm4 (S⁻¹ - etaMat4) ≤ (5 / 4 : ℝ) * matL1Norm4 (S - etaMat4) := by
  -- 1. Any `M` with `matL1Norm4 (M - etaMat4) ≤ 1 / 5` has `IsUnit M.det`.
  have hunit_of_near : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
      matL1Norm4 (M - etaMat4) ≤ 1 / 5 → IsUnit M.det := by
    intro M hM
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv_ne, hMv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let B : Matrix (Fin 4) (Fin 4) ℝ := -(etaMat4 * (M - etaMat4))
    have hB_l1 : matL1Norm4 B = matL1Norm4 (M - etaMat4) := by
      dsimp only [matL1Norm4, B, etaMat4, minkowskiMetric4]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [Matrix.neg_apply, abs_neg, Matrix.diagonal_mul]
      split_ifs <;> simp [abs_sub_comm]
    have hv_eq : v = B.mulVec v := by
      have h1 : (etaMat4 * M).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hMv0, Matrix.mulVec_zero]
      have h2 : etaMat4 * M = 1 - B := by
        dsimp only [B]
        rw [sub_neg_eq_add, Matrix.mul_sub, etaMat4_mul_self]
        ext μ ν; simp [Matrix.add_apply, Matrix.sub_apply]
      rw [h2, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      exact h1
    let v_sum : ℝ := ∑ μ : Fin 4, |v μ|
    have hv_pos : 0 < v_sum := by
      by_contra hnot
      have h0 : v_sum = 0 :=
        le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun μ' _ => abs_nonneg (v μ'))
      apply hv_ne; ext μ
      have hle : |v μ| ≤ v_sum :=
        Finset.single_le_sum (f := fun μ' => |v μ'|)
          (fun μ' _ => abs_nonneg (v μ')) (Finset.mem_univ μ)
      have hμ0 : |v μ| = 0 := le_antisymm (by linarith [hle, h0]) (abs_nonneg (v μ))
      change v μ = 0
      exact abs_eq_zero.mp hμ0
    have hv_le : v_sum ≤ (1 / 5 : ℝ) * v_sum := by
      calc ∑ μ : Fin 4, |v μ|
          = ∑ μ : Fin 4, |(B.mulVec v) μ| := by conv_lhs => rw [hv_eq]
        _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |B μ ν| * |v ν| := by
            refine Finset.sum_le_sum fun μ _ => ?_
            dsimp only [Matrix.mulVec, dotProduct]
            exact le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun ν _ => by rw [abs_mul])
        _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |B μ ν| * v_sum := by
            refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ =>
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun ν' => |v ν'|)
                  (fun ν' _ => abs_nonneg (v ν')) (Finset.mem_univ ν)) (abs_nonneg (B μ ν))
        _ = matL1Norm4 B * v_sum := by
            dsimp only [matL1Norm4]; simp only [← Finset.sum_mul]
        _ ≤ (1 / 5 : ℝ) * v_sum := by
            rw [hB_l1]; exact mul_le_mul_of_nonneg_right hM hv_pos.le
    linarith
  have hS_unit : IsUnit S.det := hunit_of_near S hnear
  -- 2. Homotopy `S_θ = etaMat4 + θ • (S - etaMat4)` on `[0, 1]` gives `S.det < 0`.
  have hS_det_neg : S.det < 0 := by
    let S_seg : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun θ => etaMat4 + θ • (S - etaMat4)
    have hseg_ne : ∀ θ ∈ Icc (0 : ℝ) 1, (S_seg θ).det ≠ 0 := by
      intro θ hθ
      refine (isUnit_iff_ne_zero.mp (hunit_of_near (S_seg θ) ?_))
      have hdiff : S_seg θ - etaMat4 = θ • (S - etaMat4) := add_sub_cancel_left _ _
      rw [hdiff]
      have hl1 : matL1Norm4 (θ • (S - etaMat4)) = θ * matL1Norm4 (S - etaMat4) := by
        dsimp only [matL1Norm4]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hθ.1]
      rw [hl1]
      have h1 : θ * matL1Norm4 (S - etaMat4) ≤ 1 * matL1Norm4 (S - etaMat4) :=
        mul_le_mul_of_nonneg_right hθ.2 (matL1Norm4_nonneg _)
      linarith [h1, hnear]
    have hdet_cont : Continuous (fun θ : ℝ => (S_seg θ).det) := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : SpacetimePt4 => (S_seg (p 0)).det) := by
        have hcd_on : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : SpacetimePt4 => (S_seg (p 0)).det) Set.univ :=
          contDiffOn_det4 fun α β => by
            dsimp only [S_seg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            exact contDiffOn_const.add
              ((coordCLM4 0).contDiff.contDiffOn.mul contDiffOn_const)
        exact contDiffOn_univ.mp hcd_on
      have hfn : (fun θ : ℝ => (S_seg θ).det) =
          fun θ : ℝ => (S_seg ((θ • basisE4 0) 0)).det := by
        funext θ
        have h0 : (θ • basisE4 0) 0 = θ := by simp [basisE4_apply]
        rw [h0]
      rw [hfn]
      exact hcd.continuous.comp (continuous_id.smul continuous_const)
    by_contra hnot
    have hge0 : 0 ≤ (S_seg 1).det := by
      have h1 : S_seg 1 = S := by dsimp only [S_seg]; rw [one_smul, add_sub_cancel]
      rw [h1]; exact le_of_not_gt hnot
    have h0_lt : (S_seg 0).det < 0 := by
      have h0 : S_seg 0 = etaMat4 := by dsimp only [S_seg]; rw [zero_smul, add_zero]
      rw [h0, etaMat4_det]; norm_num
    have hmem : (0 : ℝ) ∈ Icc ((S_seg 0).det) ((S_seg 1).det) := ⟨h0_lt.le, hge0⟩
    obtain ⟨θ₀, hθ₀_mem, hθ₀_zero⟩ :=
      intermediate_value_Icc zero_le_one hdet_cont.continuousOn hmem
    exact hseg_ne θ₀ hθ₀_mem hθ₀_zero
  -- 3. Neumann perturbation identity `S⁻¹ - etaMat4 = B * etaMat4 + B * (S⁻¹ - etaMat4)`.
  refine ⟨hS_unit, hS_det_neg, ?_⟩
  let B : Matrix (Fin 4) (Fin 4) ℝ := -(etaMat4 * (S - etaMat4))
  have hB_l1 : matL1Norm4 B = matL1Norm4 (S - etaMat4) := by
    dsimp only [matL1Norm4, B, etaMat4, minkowskiMetric4]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.neg_apply, abs_neg, Matrix.diagonal_mul]
    split_ifs <;> simp [abs_sub_comm]
  have hB_eta_l1 : matL1Norm4 (B * etaMat4) = matL1Norm4 (S - etaMat4) := by
    rw [← hB_l1]
    dsimp only [matL1Norm4, etaMat4, minkowskiMetric4]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.mul_diagonal]
    split_ifs <;> simp
  have hid_inv : S⁻¹ - etaMat4 = B * etaMat4 + B * (S⁻¹ - etaMat4) := by
    have h1 : etaMat4 * S = 1 - B := by
      dsimp only [B]
      rw [sub_neg_eq_add, Matrix.mul_sub, etaMat4_mul_self]
      ext μ ν; simp [Matrix.add_apply, Matrix.sub_apply]
    have h2 : (etaMat4 * S) * S⁻¹ = etaMat4 := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS_unit, Matrix.mul_one]
    rw [h1, Matrix.sub_mul, Matrix.one_mul] at h2
    have h3 : S⁻¹ - etaMat4 = B * S⁻¹ := by
      ext μ ν
      have h := congrFun (congrFun h2 μ) ν
      dsimp only [Matrix.sub_apply] at h ⊢
      linarith
    have h4 : B * S⁻¹ = B * etaMat4 + B * (S⁻¹ - etaMat4) := by
      rw [Matrix.mul_sub]; ext μ ν; simp [Matrix.add_apply, Matrix.sub_apply]
    exact h3.trans h4
  let D_inv : Matrix (Fin 4) (Fin 4) ℝ := S⁻¹ - etaMat4
  have hid_D : D_inv = B * etaMat4 + B * D_inv := hid_inv
  have hl1_ineq :
      matL1Norm4 D_inv ≤ matL1Norm4 (S - etaMat4) + (1 / 5 : ℝ) * matL1Norm4 D_inv := by
    have hstep1 : matL1Norm4 D_inv = matL1Norm4 (B * etaMat4 + B * D_inv) :=
      congrArg matL1Norm4 hid_D
    have hstep2 : matL1Norm4 (B * etaMat4 + B * D_inv) ≤
        matL1Norm4 (B * etaMat4) + matL1Norm4 (B * D_inv) := matL1Norm4_add_le _ _
    have hstep3 : matL1Norm4 (B * D_inv) ≤ matL1Norm4 B * matL1Norm4 D_inv :=
      matL1Norm4_mul_le B D_inv
    have hstep4 : matL1Norm4 B * matL1Norm4 D_inv ≤ (1 / 5 : ℝ) * matL1Norm4 D_inv := by
      rw [hB_l1]
      exact mul_le_mul_of_nonneg_right hnear (matL1Norm4_nonneg D_inv)
    linarith [hstep1, hstep2, hstep3, hstep4, hB_eta_l1]
  change matL1Norm4 D_inv ≤ (5 / 4 : ℝ) * matL1Norm4 (S - etaMat4)
  linarith [hl1_ineq]

/-- Any symmetric metric field `g4 : Sym2Field4` on `U` satisfying `matL1Norm4 (g4 z - etaMat4) ≤ 1 / 5`
for all `z ∈ U` is a Lorentzian metric (`IsLorentzianMetric4 g4 U`). -/
lemma isLorentzianMetric4_of_near_etaMat4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hsym : ∀ z ∈ U, (g4 z).IsSymm)
    (hnear : ∀ z ∈ U, matL1Norm4 (g4 z - etaMat4) ≤ 1 / 5) :
    IsLorentzianMetric4 g4 U := by
  refine {
    symm := hsym
    det_neg := fun z hz => (near_etaMat4_invertible_and_inv_bound (hnear z hz)).2.1
    exists_timelike := fun z hz => ⟨Pi.single 0 1, ?_⟩
    spatial_posDef := fun z hz => ?_
  }
  · have h00 : |g4 z 0 0 - (-1 : ℝ)| ≤ 1 / 5 := by
      have h1 := abs_entry_le_matL1Norm4 (g4 z - etaMat4) 0 0
      have he : etaMat4 0 0 = -1 := by dsimp only [etaMat4, minkowskiMetric4]; simp
      rw [Matrix.sub_apply, he] at h1
      exact le_trans h1 (hnear z hz)
    dsimp only [dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_four, Pi.single_apply]
    norm_num
    linarith [(abs_le.mp h00).2]
  · let E : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun μ i =>
      if μ = spatialIdx4 i then 1 else 0
    refine ⟨E, ?_⟩
    let H : Matrix (Fin 3) (Fin 3) ℝ := Eᵀ * g4 z * E
    have hH_entry : ∀ i j : Fin 3, H i j = g4 z (spatialIdx4 i) (spatialIdx4 j) := by
      intro i j
      dsimp only [H, E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      simp only [Fin.sum_univ_four,
        (show (1 : Fin 4) = spatialIdx4 0 from rfl),
        (show (2 : Fin 4) = spatialIdx4 1 from rfl),
        (show (3 : Fin 4) = spatialIdx4 2 from rfl)]
      fin_cases i <;> fin_cases j <;> simp [spatialIdx4]
    have hH_herm : H.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      dsimp only [Matrix.transpose_apply]
      rw [hH_entry j i, hH_entry i j]
      exact (hsym z hz).apply (spatialIdx4 i) (spatialIdx4 j)
    have hH_near : ∑ i : Fin 3, ∑ j : Fin 3, |H i j - (if i = j then 1 else 0)| ≤ 1 / 5 := by
      have hsub_sum :
          ∑ i : Fin 3, ∑ j : Fin 3, |H i j - (if i = j then 1 else 0)| ≤
            matL1Norm4 (g4 z - etaMat4) := by
        have heq : ∀ i j : Fin 3,
            |H i j - (if i = j then 1 else 0)| =
              |(g4 z - etaMat4) (spatialIdx4 i) (spatialIdx4 j)| := by
          intro i j
          rw [hH_entry i j, Matrix.sub_apply]
          dsimp only [etaMat4, minkowskiMetric4]
          simp [Matrix.diagonal_apply, spatialIdx4_ne_zero, spatialIdx4_injective.eq_iff]
        simp_rw [heq]
        dsimp only [matL1Norm4]
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, spatialIdx4, Matrix.sub_apply]
        norm_num
        have hnn : ∀ a b : Fin 4, 0 ≤ |g4 z a b - etaMat4 a b| := fun _ _ => abs_nonneg _
        linarith [hnn 0 0, hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 0, hnn 2 0, hnn 3 0]
      exact le_trans hsub_sum (hnear z hz)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH_herm, fun w hw => ?_⟩
    rw [star_trivial]
    let S_w : ℝ := ∑ i : Fin 3, (w i) ^ 2
    have hSw_pos : 0 < S_w := by
      by_contra hnot
      have h0 : S_w = 0 :=
        le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      apply hw; ext i
      have hi0 : (w i) ^ 2 = 0 := le_antisymm
        (by rw [← h0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        (sq_nonneg _)
      exact sq_eq_zero_iff.mp hi0
    have hdiff_q : dotProduct w (H.mulVec w) - S_w =
        ∑ i : Fin 3, ∑ j : Fin 3, (w i * w j) * (H i j - (if i = j then 1 else 0)) := by
      dsimp only [dotProduct, Matrix.mulVec, S_w]
      simp only [Fin.sum_univ_three]
      simp; ring
    have hij_le : ∀ i j : Fin 3, |w i * w j| ≤ S_w := by
      intro i j
      have hi : (w i) ^ 2 ≤ S_w :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hj : (w j) ^ 2 ≤ S_w :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (w i + w j), hi, hj],
        by nlinarith [sq_nonneg (w i - w j), hi, hj]⟩
    have herr : |dotProduct w (H.mulVec w) - S_w| ≤ (1 / 5 : ℝ) * S_w := by
      rw [hdiff_q]
      calc |∑ i : Fin 3, ∑ j : Fin 3, (w i * w j) * (H i j - (if i = j then 1 else 0))|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, |w i * w j| * |H i j - (if i = j then 1 else 0)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
            exact le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun j _ => by rw [abs_mul])
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, S_w * |H i j - (if i = j then 1 else 0)| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hij_le i j) (abs_nonneg _)
        _ = S_w * ∑ i : Fin 3, ∑ j : Fin 3, |H i j - (if i = j then 1 else 0)| := by
            simp only [← Finset.mul_sum]
        _ ≤ S_w * (1 / 5 : ℝ) := mul_le_mul_of_nonneg_left hH_near hSw_pos.le
        _ = (1 / 5 : ℝ) * S_w := mul_comm _ _
    linarith [(abs_le.mp herr).1, hSw_pos]

/-! #### 2B. `5 × 5` Symmetric Hyperbolic Principal Matrices `redWaveA0`, `redWaveAk` and Conormal Flux -/

/-- Embedding `Fin 3 → Fin 5` indexing the three spatial gradient slots `q_0, q_1, q_2` (`2, 3, 4`)
inside `w = (g, p, q_0, q_1, q_2)`. -/
def qSlotIdx5 (i : Fin 3) : Fin 5 := ⟨i.val + 2, by omega⟩

lemma qSlotIdx5_ne_zero (i : Fin 3) : qSlotIdx5 i ≠ 0 := by
  intro h; have := congrArg Fin.val h; dsimp [qSlotIdx5] at this; omega

lemma qSlotIdx5_ne_one (i : Fin 3) : qSlotIdx5 i ≠ 1 := by
  intro h; have := congrArg Fin.val h; dsimp [qSlotIdx5] at this; omega

lemma qSlotIdx5_injective : Function.Injective qSlotIdx5 := by
  intro i j h; have := congrArg Fin.val h; dsimp [qSlotIdx5] at this; ext; omega

/-- `5 × 5` symmetric time matrix `A⁰(G) = diag(1, -(symPart4 G)⁻¹ 0 0, ((symPart4 G)⁻¹)_{i+1, j+1})`
for the first-order reduced Einstein system `w = (g, p, q_0, q_1, q_2)`. -/
def redWaveA0 (G : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let G_inv := (symPart4 G)⁻¹
  Matrix.of fun a b =>
    if a = 0 ∧ b = 0 then 1
    else if a = 1 ∧ b = 1 then - G_inv 0 0
    else if ha : 2 ≤ a.val then
      if hb : 2 ≤ b.val then
        G_inv (spatialIdx4 ⟨a.val - 2, by omega⟩) (spatialIdx4 ⟨b.val - 2, by omega⟩)
      else 0
    else 0

/-- `5 × 5` symmetric spatial matrix `A^k(G)` (`k : Fin 3`), with `(1, 1)` entry
`-2 (symPart4 G)⁻¹ 0 (k+1)` and symmetric `(1, j+2)` / `(i+2, 1)` entries
`- (symPart4 G)⁻¹ (k+1) (j+1)`. -/
def redWaveAk (G : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 3) : Matrix (Fin 5) (Fin 5) ℝ :=
  let G_inv := (symPart4 G)⁻¹
  Matrix.of fun a b =>
    if a = 1 ∧ b = 1 then -2 * G_inv 0 (spatialIdx4 k)
    else if a = 1 then
      if hb : 2 ≤ b.val then - G_inv (spatialIdx4 k) (spatialIdx4 ⟨b.val - 2, by omega⟩)
      else 0
    else if b = 1 then
      if ha : 2 ≤ a.val then - G_inv (spatialIdx4 ⟨a.val - 2, by omega⟩) (spatialIdx4 k)
      else 0
    else 0

lemma redWaveA0_isSymm (G : Matrix (Fin 4) (Fin 4) ℝ) : (redWaveA0 G).IsSymm := by
  have hinv_sym : (symPart4 G)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (symPart4_isSymm G).eq]
  ext a b
  dsimp only [Matrix.transpose_apply, redWaveA0, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;>
    (simp only [spatialIdx4]; try norm_num; try linarith [hinv_sym.apply 1 2, hinv_sym.apply 1 3, hinv_sym.apply 2 3])

lemma redWaveAk_isSymm (G : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 3) : (redWaveAk G k).IsSymm := by
  have hinv_sym : (symPart4 G)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (symPart4_isSymm G).eq]
  ext a b
  dsimp only [Matrix.transpose_apply, redWaveAk, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    (simp only [spatialIdx4]; try norm_num; try linarith [hinv_sym.apply 1 2, hinv_sym.apply 1 3, hinv_sym.apply 2 3])

/-- Uniform spectral equivalence `(1 / 2) ∑ (v c)² ≤ vᵀ (redWaveA0 G) v ≤ (3 / 2) ∑ (v c)²`,
positive definiteness, and invertibility of `redWaveA0 G` whenever
`matL1Norm4 (symPart4 G - etaMat4) ≤ 1 / 5`. -/
lemma redWaveA0_posDef_and_quad_bounds {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hnear : matL1Norm4 (symPart4 G - etaMat4) ≤ 1 / 5) :
    (∀ v : Fin 5 → ℝ,
      (1 / 2 : ℝ) * (∑ c : Fin 5, (v c) ^ 2) ≤ dotProduct v ((redWaveA0 G).mulVec v) ∧
      dotProduct v ((redWaveA0 G).mulVec v) ≤ (3 / 2 : ℝ) * (∑ c : Fin 5, (v c) ^ 2)) ∧
    (redWaveA0 G).PosDef ∧
    IsUnit (redWaveA0 G).det := by
  obtain ⟨_, _, hinv_l1⟩ := near_etaMat4_invertible_and_inv_bound hnear
  have hl1_quarter : matL1Norm4 ((symPart4 G)⁻¹ - etaMat4) ≤ 1 / 4 := by linarith [hinv_l1, hnear]
  let G_inv := (symPart4 G)⁻¹
  have h00_bd : |(-G_inv 0 0) - 1| ≤ 1 / 4 := by
    have h1 := le_trans (abs_entry_le_matL1Norm4 (G_inv - etaMat4) 0 0) hl1_quarter
    have he : etaMat4 0 0 = -1 := by dsimp only [etaMat4, minkowskiMetric4]; simp
    rw [Matrix.sub_apply, he] at h1
    have hrw : -G_inv 0 0 - 1 = -(G_inv 0 0 - -1) := by ring
    rw [hrw, abs_neg]; exact h1
  have hsp_l1 : ∑ i : Fin 3, ∑ j : Fin 3,
      |G_inv (spatialIdx4 i) (spatialIdx4 j) - (if i = j then 1 else 0)| ≤ 1 / 4 := by
    have heq : ∀ i j : Fin 3,
        |G_inv (spatialIdx4 i) (spatialIdx4 j) - (if i = j then 1 else 0)| =
          |(G_inv - etaMat4) (spatialIdx4 i) (spatialIdx4 j)| := by
      intro i j
      rw [Matrix.sub_apply]
      dsimp only [etaMat4, minkowskiMetric4]
      simp [Matrix.diagonal_apply, spatialIdx4_ne_zero, spatialIdx4_injective.eq_iff]
    simp_rw [heq]
    have hsub :
        ∑ i : Fin 3, ∑ j : Fin 3, |(G_inv - etaMat4) (spatialIdx4 i) (spatialIdx4 j)| ≤
          matL1Norm4 (G_inv - etaMat4) := by
      dsimp only [matL1Norm4]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, spatialIdx4, Matrix.sub_apply]
      norm_num
      have hnn : ∀ a b : Fin 4, 0 ≤ |G_inv a b - etaMat4 a b| := fun _ _ => abs_nonneg _
      linarith [hnn 0 0, hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 0, hnn 2 0, hnn 3 0]
    exact le_trans hsub hl1_quarter
  have hquad : ∀ v : Fin 5 → ℝ,
      (1 / 2 : ℝ) * (∑ c : Fin 5, (v c) ^ 2) ≤ dotProduct v ((redWaveA0 G).mulVec v) ∧
      dotProduct v ((redWaveA0 G).mulVec v) ≤ (3 / 2 : ℝ) * (∑ c : Fin 5, (v c) ^ 2) := by
    intro v
    let S_q : ℝ := (v 2) ^ 2 + (v 3) ^ 2 + (v 4) ^ 2
    have hSq_nn : 0 ≤ S_q := by dsimp only [S_q]; positivity
    have hquad_exp :
        dotProduct v ((redWaveA0 G).mulVec v) - (∑ c : Fin 5, (v c) ^ 2) =
          ((-G_inv 0 0) - 1) * (v 1) ^ 2 +
          ∑ i : Fin 3, ∑ j : Fin 3,
            (v (qSlotIdx5 i) * v (qSlotIdx5 j)) *
              (G_inv (spatialIdx4 i) (spatialIdx4 j) - (if i = j then 1 else 0)) := by
      dsimp only [dotProduct, Matrix.mulVec, redWaveA0, Matrix.of_apply, qSlotIdx5, spatialIdx4]
      simp only [Fin.sum_univ_five, Fin.sum_univ_three]
      norm_num
      ring
    have hij_le : ∀ i j : Fin 3, |v (qSlotIdx5 i) * v (qSlotIdx5 j)| ≤ S_q := by
      intro i j
      have hi : (v (qSlotIdx5 i)) ^ 2 ≤ S_q := by
        fin_cases i
        · change (v 2) ^ 2 ≤ S_q; dsimp only [S_q]; nlinarith [sq_nonneg (v 3), sq_nonneg (v 4)]
        · change (v 3) ^ 2 ≤ S_q; dsimp only [S_q]; nlinarith [sq_nonneg (v 2), sq_nonneg (v 4)]
        · change (v 4) ^ 2 ≤ S_q; dsimp only [S_q]; nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
      have hj : (v (qSlotIdx5 j)) ^ 2 ≤ S_q := by
        fin_cases j
        · change (v 2) ^ 2 ≤ S_q; dsimp only [S_q]; nlinarith [sq_nonneg (v 3), sq_nonneg (v 4)]
        · change (v 3) ^ 2 ≤ S_q; dsimp only [S_q]; nlinarith [sq_nonneg (v 2), sq_nonneg (v 4)]
        · change (v 4) ^ 2 ≤ S_q; dsimp only [S_q]; nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (v (qSlotIdx5 i) + v (qSlotIdx5 j)), hi, hj],
        by nlinarith [sq_nonneg (v (qSlotIdx5 i) - v (qSlotIdx5 j)), hi, hj]⟩
    have herr_q :
        |∑ i : Fin 3, ∑ j : Fin 3,
          (v (qSlotIdx5 i) * v (qSlotIdx5 j)) *
            (G_inv (spatialIdx4 i) (spatialIdx4 j) - (if i = j then 1 else 0))| ≤
        (1 / 4 : ℝ) * S_q := by
      calc |∑ i : Fin 3, ∑ j : Fin 3,
              (v (qSlotIdx5 i) * v (qSlotIdx5 j)) *
                (G_inv (spatialIdx4 i) (spatialIdx4 j) - (if i = j then 1 else 0))|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3,
              |v (qSlotIdx5 i) * v (qSlotIdx5 j)| *
                |G_inv (spatialIdx4 i) (spatialIdx4 j) - (if i = j then 1 else 0)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
            exact le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun j _ => by rw [abs_mul])
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
              S_q * |G_inv (spatialIdx4 i) (spatialIdx4 j) - (if i = j then 1 else 0)| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hij_le i j) (abs_nonneg _)
        _ = S_q * ∑ i : Fin 3, ∑ j : Fin 3,
              |G_inv (spatialIdx4 i) (spatialIdx4 j) - (if i = j then 1 else 0)| := by
            simp only [← Finset.mul_sum]
        _ ≤ S_q * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hsp_l1 hSq_nn
        _ = (1 / 4 : ℝ) * S_q := mul_comm _ _
    have herr_1 : |((-G_inv 0 0) - 1) * (v 1) ^ 2| ≤ (1 / 4 : ℝ) * (v 1) ^ 2 := by
      rw [abs_mul, abs_sq]
      exact mul_le_mul_of_nonneg_right h00_bd (sq_nonneg _)
    have htot :
        |dotProduct v ((redWaveA0 G).mulVec v) - (∑ c : Fin 5, (v c) ^ 2)| ≤
          (1 / 2 : ℝ) * (∑ c : Fin 5, (v c) ^ 2) := by
      rw [hquad_exp]
      have htri := abs_add_le (((-G_inv 0 0) - 1) * (v 1) ^ 2)
        (∑ i : Fin 3, ∑ j : Fin 3,
          (v (qSlotIdx5 i) * v (qSlotIdx5 j)) *
            (G_inv (spatialIdx4 i) (spatialIdx4 j) - (if i = j then 1 else 0)))
      have hsum5 : ∑ c : Fin 5, (v c) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + S_q := by
        dsimp only [S_q]; simp only [Fin.sum_univ_five]; ring
      rw [hsum5]
      nlinarith [htri, herr_1, herr_q, sq_nonneg (v 0), sq_nonneg (v 1), hSq_nn]
    obtain ⟨h1, h2⟩ := abs_le.mp htot
    exact ⟨by linarith, by linarith⟩
  have hpos : (redWaveA0 G).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hherm : (redWaveA0 G).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact redWaveA0_isSymm G
    refine ⟨hherm, fun v hv => ?_⟩
    rw [star_trivial]
    have hsum_pos : 0 < ∑ c : Fin 5, (v c) ^ 2 := by
      by_contra hnot
      have h0 : ∑ c : Fin 5, (v c) ^ 2 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      apply hv; ext c
      have hc0 : (v c) ^ 2 = 0 := le_antisymm
        (by rw [← h0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c))
        (sq_nonneg _)
      exact sq_eq_zero_iff.mp hc0
    exact lt_of_lt_of_le (by positivity) (hquad v).1
  exact ⟨hquad, hpos, isUnit_iff_ne_zero.mpr hpos.det_pos.ne'⟩

/-- Pointwise Euclidean bound `∑ c, (((redWaveA0 G)⁻¹.mulVec v) c)² ≤ 4 * ∑ c, (v c)²` whenever
`matL1Norm4 (symPart4 G - etaMat4) ≤ 1 / 5`. -/
lemma redWaveA0_inv_mulVec_sq_le {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hnear : matL1Norm4 (symPart4 G - etaMat4) ≤ 1 / 5) (v : Fin 5 → ℝ) :
    ∑ c : Fin 5, (((redWaveA0 G)⁻¹.mulVec v) c) ^ 2 ≤ 4 * ∑ c : Fin 5, (v c) ^ 2 := by
  obtain ⟨hquad, _, hunit⟩ := redWaveA0_posDef_and_quad_bounds hnear
  let u : Fin 5 → ℝ := (redWaveA0 G)⁻¹.mulVec v
  have hAu : (redWaveA0 G).mulVec u = v := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hlo := (hquad u).1
  rw [hAu] at hlo
  -- Cauchy–Schwarz `2 * (u ⬝ᵥ v) ≤ (1 / 2) ∑ u² + 2 ∑ v²`.
  have hcs : dotProduct u v ≤
      (1 / 4 : ℝ) * (∑ c : Fin 5, (u c) ^ 2) + ∑ c : Fin 5, (v c) ^ 2 := by
    dsimp only [dotProduct]
    have hpt : ∀ c : Fin 5, u c * v c ≤ (1 / 4 : ℝ) * (u c) ^ 2 + (v c) ^ 2 := fun c => by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * u c - v c)]
    calc ∑ c : Fin 5, u c * v c
        ≤ ∑ c : Fin 5, ((1 / 4 : ℝ) * (u c) ^ 2 + (v c) ^ 2) :=
          Finset.sum_le_sum fun c _ => hpt c
      _ = (1 / 4 : ℝ) * (∑ c : Fin 5, (u c) ^ 2) + ∑ c : Fin 5, (v c) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Conormal matrix `A(ξ) = ξ_0 A⁰(G) + ∑_{k=0}^2 ξ_{k+1} A^k(G)` of the first-order reduced
Einstein wave system. -/
def redWaveConormal (G : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ξ 0 • redWaveA0 G + ∑ k : Fin 3, ξ (spatialIdx4 k) • redWaveAk G k

/-- **Exact Polynomial Square-Completion Identity and Nonnegative Conormal Flux
(`redWaveConormal_quad_nonneg`)**:
For every `G` with `matL1Norm4 (symPart4 G - etaMat4) ≤ 1 / 5` and every future-causal-nonnegative
covector `ξ : Fin 4 → ℝ` (`0 < ξ 0` and `ξᵀ (symPart4 G)⁻¹ ξ ≤ 0`), the quadratic conormal flux
`vᵀ (redWaveConormal G ξ) v` is nonnegative for all `v : Fin 5 → ℝ`. -/
lemma redWaveConormal_quad_nonneg {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hnear : matL1Norm4 (symPart4 G - etaMat4) ≤ 1 / 5)
    {ξ : Fin 4 → ℝ} (hξ0 : 0 < ξ 0)
    (hξ_causal : dotProduct ξ (((symPart4 G)⁻¹).mulVec ξ) ≤ 0)
    (v : Fin 5 → ℝ) :
    0 ≤ dotProduct v ((redWaveConormal G ξ).mulVec v) := by
  let G_inv := (symPart4 G)⁻¹
  have hinv_sym : G_inv.IsSymm := by
    dsimp only [G_inv]
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (symPart4_isSymm G).eq]
  let w_q : Fin 3 → ℝ := fun i => ξ 0 * v (qSlotIdx5 i) - v 1 * ξ (spatialIdx4 i)
  let v_emb : Fin 5 → ℝ := fun c =>
    if hc : 2 ≤ c.val then w_q ⟨c.val - 2, by omega⟩ else 0
  have hsq_id :
      ξ 0 * dotProduct v ((redWaveConormal G ξ).mulVec v) =
        (ξ 0) ^ 2 * (v 0) ^ 2 +
        dotProduct v_emb ((redWaveA0 G).mulVec v_emb) -
        (v 1) ^ 2 * dotProduct ξ (G_inv.mulVec ξ) := by
    dsimp only [redWaveConormal, redWaveA0, redWaveAk, v_emb, w_q, qSlotIdx5, spatialIdx4,
      dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, G_inv] at hinv_sym ⊢
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_three]
    norm_num
    rw [hinv_sym.apply 0 1, hinv_sym.apply 0 2, hinv_sym.apply 0 3,
      hinv_sym.apply 1 2, hinv_sym.apply 1 3, hinv_sym.apply 2 3]
    ring
  obtain ⟨hquad, _, _⟩ := redWaveA0_posDef_and_quad_bounds hnear
  have hv_emb_nn : 0 ≤ dotProduct v_emb ((redWaveA0 G).mulVec v_emb) :=
    le_trans (by positivity) (hquad v_emb).1
  have hprod_nn : 0 ≤ ξ 0 * dotProduct v ((redWaveConormal G ξ).mulVec v) := by
    rw [hsq_id]
    nlinarith [sq_nonneg (ξ 0 * v 0), hv_emb_nn, sq_nonneg (v 1), hξ_causal]
  nlinarith [hξ0, hprod_nn]

/-! ### 3. Symbolic `3D` Periodic Mesh `Grid3 N`, Summation by Parts, Discrete Sobolev, and Sampling -/

/-- Symbolic `3D` periodic spatial lattice `(Fin 3 → ZMod N)` with `N³` nodes when `[NeZero N]`. -/
abbrev Grid3 (N : ℕ) : Type := Fin 3 → ZMod N

/-- Unit lattice step vector `e_i` on `Grid3 N`. -/
def gridBasis3 (N : ℕ) (i : Fin 3) : Grid3 N := Pi.single i 1

/-- Forward spatial shift `(S_i^+ u)(m) = u(m + e_i)`. -/
def gridShiftPos {N : ℕ} {α : Type*} (i : Fin 3) (u : Grid3 N → α) (m : Grid3 N) : α :=
  u (m + gridBasis3 N i)

/-- Backward spatial shift `(S_i^- u)(m) = u(m - e_i)`. -/
def gridShiftNeg {N : ℕ} {α : Type*} (i : Fin 3) (u : Grid3 N → α) (m : Grid3 N) : α :=
  u (m - gridBasis3 N i)

/-- Forward difference `(Δ_i u)(m) = (u(m + e_i) - u(m)) / h`. -/
def gridFwdDiff {N : ℕ} (h : ℝ) (i : Fin 3) (u : Grid3 N → ℝ) (m : Grid3 N) : ℝ :=
  (u (m + gridBasis3 N i) - u m) / h

/-- Centered difference `(D_i u)(m) = (u(m + e_i) - u(m - e_i)) / (2 h)`. -/
def gridCenDiff {N : ℕ} (h : ℝ) (i : Fin 3) (u : Grid3 N → ℝ) (m : Grid3 N) : ℝ :=
  (u (m + gridBasis3 N i) - u (m - gridBasis3 N i)) / (2 * h)

/-- Iterated forward difference `Δ^α u` for a spatial multi-index `α : List (Fin 3)`. -/
def gridIterFwdDiff {N : ℕ} (h : ℝ) : List (Fin 3) → (Grid3 N → ℝ) → (Grid3 N → ℝ)
  | [], u => u
  | i :: α, u => gridFwdDiff h i (gridIterFwdDiff h α u)

/-- Discrete `L²` norm squared `h³ ∑_{m ∈ Grid3 N} u(m)²`. -/
def gridL2Sq {N : ℕ} [NeZero N] (h : ℝ) (u : Grid3 N → ℝ) : ℝ :=
  h ^ 3 * ∑ m : Grid3 N, (u m) ^ 2

/-- Discrete `L²` norm `√(h³ ∑_{m ∈ Grid3 N} u(m)²)`. -/
def gridL2Norm {N : ℕ} [NeZero N] (h : ℝ) (u : Grid3 N → ℝ) : ℝ :=
  Real.sqrt (gridL2Sq h u)

/-- Discrete `L^∞` supremum norm `∑`-free max on `Grid3 N` (`Finset.univ.sup'`). -/
def gridSupNorm {N : ℕ} [NeZero N] (u : Grid3 N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun m => |u m|)

lemma gridSupNorm_nonneg {N : ℕ} [NeZero N] (u : Grid3 N → ℝ) : 0 ≤ gridSupNorm u := by
  have h0 : (0 : Grid3 N) ∈ (Finset.univ : Finset (Grid3 N)) := Finset.mem_univ 0
  exact le_trans (abs_nonneg (u 0))
    (Finset.le_sup' (f := fun m => |u m|) h0)

lemma abs_le_gridSupNorm {N : ℕ} [NeZero N] (u : Grid3 N → ℝ) (m : Grid3 N) :
    |u m| ≤ gridSupNorm u :=
  Finset.le_sup' (f := fun n => |u n|) (Finset.mem_univ m)

lemma gridSupNorm_le_iff {N : ℕ} [NeZero N] {u : Grid3 N → ℝ} {B : ℝ} :
    gridSupNorm u ≤ B ↔ ∀ m : Grid3 N, |u m| ≤ B := by
  dsimp only [gridSupNorm]
  rw [Finset.sup'_le_iff]
  exact ⟨fun h m => h m (Finset.mem_univ m), fun h m _ => h m⟩

lemma gridSum_shift_add {N : ℕ} [NeZero N] (f : Grid3 N → ℝ) (c : Grid3 N) :
    (∑ m : Grid3 N, f (m + c)) = ∑ m : Grid3 N, f m :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl

lemma gridSum_shift_sub {N : ℕ} [NeZero N] (f : Grid3 N → ℝ) (c : Grid3 N) :
    (∑ m : Grid3 N, f (m - c)) = ∑ m : Grid3 N, f m :=
  Fintype.sum_equiv (Equiv.subRight c) _ _ fun _ => rfl

lemma gridCard_eq {N : ℕ} [NeZero N] : Fintype.card (Grid3 N) = N ^ 3 := by
  simp [Grid3, ZMod.card]

lemma gridL2Sq_nonneg {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (u : Grid3 N → ℝ) :
    0 ≤ gridL2Sq h u :=
  mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun m _ => sq_nonneg (u m))

lemma gridL2Norm_nonneg {N : ℕ} [NeZero N] (h : ℝ) (u : Grid3 N → ℝ) :
    0 ≤ gridL2Norm h u :=
  Real.sqrt_nonneg _

lemma gridL2Norm_sq {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (u : Grid3 N → ℝ) :
    (gridL2Norm h u) ^ 2 = gridL2Sq h u :=
  Real.sq_sqrt (gridL2Sq_nonneg hh u)

lemma gridL2Norm_shiftPos {N : ℕ} [NeZero N] (h : ℝ) (i : Fin 3) (u : Grid3 N → ℝ) :
    gridL2Norm h (gridShiftPos i u) = gridL2Norm h u := by
  dsimp only [gridL2Norm, gridL2Sq, gridShiftPos]
  rw [gridSum_shift_add (fun m => (u m) ^ 2) (gridBasis3 N i)]

lemma gridL2Norm_shiftNeg {N : ℕ} [NeZero N] (h : ℝ) (i : Fin 3) (u : Grid3 N → ℝ) :
    gridL2Norm h (gridShiftNeg i u) = gridL2Norm h u := by
  dsimp only [gridL2Norm, gridL2Sq, gridShiftNeg]
  rw [gridSum_shift_sub (fun m => (u m) ^ 2) (gridBasis3 N i)]

lemma gridSupNorm_shiftPos_le {N : ℕ} [NeZero N] (i : Fin 3) (u : Grid3 N → ℝ) :
    gridSupNorm (gridShiftPos i u) ≤ gridSupNorm u :=
  gridSupNorm_le_iff.mpr fun m => abs_le_gridSupNorm u (m + gridBasis3 N i)

/-- Discrete Cauchy–Schwarz inequality `|h³ ∑ u(m) v(m)| ≤ ‖u‖_{L²_h} * ‖v‖_{L²_h}`. -/
lemma gridInner_abs_le_l2 {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (u v : Grid3 N → ℝ) :
    |h ^ 3 * ∑ m : Grid3 N, u m * v m| ≤ gridL2Norm h u * gridL2Norm h v := by
  have hcs_raw :
      (∑ m : Grid3 N, |u m * v m|) ^ 2 ≤
        (∑ m : Grid3 N, (u m) ^ 2) * (∑ m : Grid3 N, (v m) ^ 2) := by
    simpa [abs_mul, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Grid3 N))
        (fun m => |u m|) (fun m => |v m|)
  have hsq :
      (h ^ 3 * ∑ m : Grid3 N, |u m * v m|) ^ 2 ≤
        (gridL2Norm h u * gridL2Norm h v) ^ 2 := by
    rw [mul_pow (h ^ 3), mul_pow (gridL2Norm h u) (gridL2Norm h v),
      gridL2Norm_sq hh u, gridL2Norm_sq hh v]
    dsimp only [gridL2Sq]
    have hh6 : 0 ≤ (h ^ 3) ^ 2 := sq_nonneg _
    calc (h ^ 3) ^ 2 * (∑ m : Grid3 N, |u m * v m|) ^ 2
        ≤ (h ^ 3) ^ 2 * ((∑ m : Grid3 N, (u m) ^ 2) * (∑ m : Grid3 N, (v m) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_raw hh6
      _ = (h ^ 3 * ∑ m : Grid3 N, (u m) ^ 2) * (h ^ 3 * ∑ m : Grid3 N, (v m) ^ 2) := by ring
  have hprod_nn : 0 ≤ gridL2Norm h u * gridL2Norm h v :=
    mul_nonneg (gridL2Norm_nonneg h u) (gridL2Norm_nonneg h v)
  have h1 : |h ^ 3 * ∑ m : Grid3 N, u m * v m| ≤ h ^ 3 * ∑ m : Grid3 N, |u m * v m| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh 3)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hh 3)
  have h2 : h ^ 3 * ∑ m : Grid3 N, |u m * v m| ≤ gridL2Norm h u * gridL2Norm h v := by
    have hnn : 0 ≤ h ^ 3 * ∑ m : Grid3 N, |u m * v m| :=
      mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun m _ => abs_nonneg _)
    nlinarith [hsq, hnn, hprod_nn]
  exact le_trans h1 h2

/-- Triangle inequality and scalar-multiplication homogeneity for `gridL2Norm`. -/
lemma gridL2Norm_add_le {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (u v : Grid3 N → ℝ) :
    gridL2Norm h (fun m => u m + v m) ≤ gridL2Norm h u + gridL2Norm h v := by
  have hsq :
      gridL2Sq h (fun m => u m + v m) ≤ (gridL2Norm h u + gridL2Norm h v) ^ 2 := by
    have hexp :
        gridL2Sq h (fun m => u m + v m) =
          gridL2Sq h u + gridL2Sq h v + 2 * (h ^ 3 * ∑ m : Grid3 N, u m * v m) := by
      dsimp only [gridL2Sq]
      have hs :
          (∑ m : Grid3 N, (u m + v m) ^ 2) =
            (∑ m : Grid3 N, (u m) ^ 2) + (∑ m : Grid3 N, (v m) ^ 2) +
              2 * ∑ m : Grid3 N, u m * v m := by
        calc (∑ m : Grid3 N, (u m + v m) ^ 2)
            = ∑ m : Grid3 N, ((u m) ^ 2 + (v m) ^ 2 + 2 * (u m * v m)) :=
              Finset.sum_congr rfl fun m _ => by ring
          _ = (∑ m : Grid3 N, (u m) ^ 2) + (∑ m : Grid3 N, (v m) ^ 2) +
                2 * ∑ m : Grid3 N, u m * v m := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs]; ring
    have hcs := le_trans (le_abs_self _) (gridInner_abs_le_l2 hh u v)
    rw [hexp, add_sq, gridL2Norm_sq hh u, gridL2Norm_sq hh v]
    linarith
  have hrhs_nn : 0 ≤ gridL2Norm h u + gridL2Norm h v :=
    add_nonneg (gridL2Norm_nonneg h u) (gridL2Norm_nonneg h v)
  rw [← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

lemma gridL2Norm_finset_sum_le {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    {h : ℝ} (hh : 0 ≤ h) (f : ι → Grid3 N → ℝ) :
    gridL2Norm h (fun m => ∑ a ∈ s, f a m) ≤ ∑ a ∈ s, gridL2Norm h (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      dsimp only [gridL2Norm, gridL2Sq]
      simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_trans (gridL2Norm_add_le hh (f a) (fun m => ∑ b ∈ s, f b m))
        (add_le_add le_rfl ih)

lemma gridL2Norm_const_mul {N : ℕ} [NeZero N] (h : ℝ)
    (c : ℝ) (u : Grid3 N → ℝ) :
    gridL2Norm h (fun m => c * u m) = |c| * gridL2Norm h u := by
  have heq : gridL2Sq h (fun m => c * u m) = c ^ 2 * gridL2Sq h u := by
    dsimp only [gridL2Sq]
    have hs : (∑ m : Grid3 N, (c * u m) ^ 2) = c ^ 2 * ∑ m : Grid3 N, (u m) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hs]; ring
  dsimp only [gridL2Norm]
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma gridL2Norm_pointwise_mul_le {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (f g : Grid3 N → ℝ) :
    gridL2Norm h (fun m => f m * g m) ≤ gridSupNorm f * gridL2Norm h g := by
  have hsq :
      gridL2Sq h (fun m => f m * g m) ≤ (gridSupNorm f) ^ 2 * gridL2Sq h g := by
    dsimp only [gridL2Sq]
    calc h ^ 3 * ∑ m : Grid3 N, (f m * g m) ^ 2
        ≤ h ^ 3 * ∑ m : Grid3 N, (gridSupNorm f) ^ 2 * (g m) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (pow_nonneg hh 3)
          rw [mul_pow]
          have hfm : (f m) ^ 2 ≤ (gridSupNorm f) ^ 2 := by
            have h1 := abs_le_gridSupNorm f m
            nlinarith [abs_nonneg (f m), gridSupNorm_nonneg f, sq_abs (f m), h1]
          exact mul_le_mul_of_nonneg_right hfm (sq_nonneg (g m))
      _ = (gridSupNorm f) ^ 2 * (h ^ 3 * ∑ m : Grid3 N, (g m) ^ 2) := by
          rw [← Finset.mul_sum]; ring
  have hrhs_nn : 0 ≤ gridSupNorm f * gridL2Norm h g :=
    mul_nonneg (gridSupNorm_nonneg f) (gridL2Norm_nonneg h g)
  rw [← Real.sqrt_sq hrhs_nn, mul_pow, gridL2Norm_sq hh g]
  exact Real.sqrt_le_sqrt hsq

/-- Centered difference `D_i u` equals the average `(1 / 2) (Δ_i u + S_i^- (Δ_i u))`, hence obeys
`‖D_i u‖_{L²_h} ≤ ‖Δ_i u‖_{L²_h}` and `‖D_i u‖_∞ ≤ ‖Δ_i u‖_∞`. -/
lemma gridCenDiff_eq_avg_fwdDiff {N : ℕ} (h : ℝ) (i : Fin 3) (u : Grid3 N → ℝ) (m : Grid3 N) :
    gridCenDiff h i u m =
      (1 / 2 : ℝ) * (gridFwdDiff h i u m + gridShiftNeg i (gridFwdDiff h i u) m) := by
  dsimp only [gridCenDiff, gridFwdDiff, gridShiftNeg]
  rw [sub_add_cancel]
  ring

lemma gridCenDiff_l2_and_sup_le {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (i : Fin 3) (u : Grid3 N → ℝ) :
    gridL2Norm h (gridCenDiff h i u) ≤ gridL2Norm h (gridFwdDiff h i u) ∧
    gridSupNorm (gridCenDiff h i u) ≤ gridSupNorm (gridFwdDiff h i u) := by
  have hfn : gridCenDiff h i u =
      fun m => (1 / 2 : ℝ) * (gridFwdDiff h i u m + gridShiftNeg i (gridFwdDiff h i u) m) :=
    funext (gridCenDiff_eq_avg_fwdDiff h i u)
  refine ⟨?_, ?_⟩
  · rw [hfn, gridL2Norm_const_mul h]
    have h1 := gridL2Norm_add_le hh (gridFwdDiff h i u) (gridShiftNeg i (gridFwdDiff h i u))
    rw [gridL2Norm_shiftNeg] at h1
    have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs]
    linarith
  · refine gridSupNorm_le_iff.mpr fun m => ?_
    rw [gridCenDiff_eq_avg_fwdDiff]
    have h1 := abs_le_gridSupNorm (gridFwdDiff h i u) m
    have h2 := abs_le_gridSupNorm (gridFwdDiff h i u) (m - gridBasis3 N i)
    dsimp only [gridShiftNeg]
    have htri := abs_add_le (gridFwdDiff h i u m) (gridFwdDiff h i u (m - gridBasis3 N i))
    rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    linarith

/-- Forward difference product rule retaining the **unshifted** first factor:
`Δ_i (f * g)(m) = f(m) (Δ_i g)(m) + (Δ_i f)(m) (S_i^+ g)(m)`. -/
lemma gridFwdDiff_mul {N : ℕ} {h : ℝ} (hh : h ≠ 0) (i : Fin 3)
    (f g : Grid3 N → ℝ) (m : Grid3 N) :
    gridFwdDiff h i (fun n => f n * g n) m =
      f m * gridFwdDiff h i g m + gridFwdDiff h i f m * gridShiftPos i g m := by
  dsimp only [gridFwdDiff, gridShiftPos]
  field_simp [hh]
  ring

/-- Commutativity of spatial forward differences `Δ_i (Δ_j u) = Δ_j (Δ_i u)` and
`Δ_i (D_j u) = D_j (Δ_i u)`. -/
lemma gridFwdDiff_comm {N : ℕ} (h : ℝ) (i j : Fin 3) (u : Grid3 N → ℝ) :
    gridFwdDiff h i (gridFwdDiff h j u) = gridFwdDiff h j (gridFwdDiff h i u) := by
  funext m
  dsimp only [gridFwdDiff]
  have hcomm : m + gridBasis3 N i + gridBasis3 N j = m + gridBasis3 N j + gridBasis3 N i := by
    abel
  rw [hcomm]
  ring

lemma gridFwdDiff_cenDiff_comm {N : ℕ} (h : ℝ) (i j : Fin 3) (u : Grid3 N → ℝ) :
    gridFwdDiff h i (gridCenDiff h j u) = gridCenDiff h j (gridFwdDiff h i u) := by
  funext m
  dsimp only [gridFwdDiff, gridCenDiff]
  have hc1 : m + gridBasis3 N i + gridBasis3 N j = m + gridBasis3 N j + gridBasis3 N i := by abel
  have hc2 : m + gridBasis3 N i - gridBasis3 N j = m - gridBasis3 N j + gridBasis3 N i := by abel
  rw [hc1, hc2]
  ring

lemma gridIterFwdDiff_cenDiff_comm {N : ℕ} (h : ℝ) (α : List (Fin 3)) (j : Fin 3)
    (u : Grid3 N → ℝ) :
    gridIterFwdDiff h α (gridCenDiff h j u) = gridCenDiff h j (gridIterFwdDiff h α u) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
      dsimp only [gridIterFwdDiff]
      rw [ih, gridFwdDiff_cenDiff_comm]

/-- Discrete forward difference of a pointwise matrix inverse:
`Δ_i (M⁻¹)_{ab}(m) = - (M(m)⁻¹ * (Δ_i M(m)) * M(m + e_i)⁻¹)_{ab}`. -/
lemma gridFwdDiff_inv_matrix {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ) (i : Fin 3)
    {M : Grid3 N → Matrix ι ι ℝ} (hdet : ∀ m : Grid3 N, IsUnit (M m).det)
    (m : Grid3 N) (a b : ι) :
    gridFwdDiff h i (fun n => (M n)⁻¹ a b) m =
      - ((M m)⁻¹ *
          (Matrix.of fun c d => gridFwdDiff h i (fun n => M n c d) m) *
          (M (m + gridBasis3 N i))⁻¹) a b := by
  let e := gridBasis3 N i
  have hdiff_mat :
      (M (m + e))⁻¹ - (M m)⁻¹ =
        - ((M m)⁻¹ * (M (m + e) - M m) * (M (m + e))⁻¹) := by
    have h1 : (M m)⁻¹ * (M (m + e) - M m) * (M (m + e))⁻¹ =
        (M m)⁻¹ - (M (m + e))⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (M (m + e)) (hdet (m + e)), Matrix.mul_one,
        Matrix.nonsing_inv_mul (M m) (hdet m), Matrix.one_mul]
    rw [h1, neg_sub]
  have hentry := congrFun (congrFun hdiff_mat a) b
  dsimp only [gridFwdDiff, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
    at hentry ⊢
  change ((M (m + e))⁻¹ a b - (M m)⁻¹ a b) / h = _
  rw [hentry, neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => by dsimp only [e]; ring

/-- **Centered Summation by Parts on `Grid3 N` for Symmetric `5 × 5` Matrix Coefficients
(`gridCentered_sum_by_parts5`)**:
For any symmetric matrix field `B : Grid3 N → Matrix (Fin 5) (Fin 5) ℝ` (`∀ m, (B m).IsSymm`)
and any vector field `v : Grid3 N → Fin 5 → ℝ`:
`2 * ∑_m v(m)ᵀ B(m) (D_i v)(m) = - ∑_m v(m)ᵀ (Δ_i B(m)) v(m + e_i)`,
and consequently
`|h³ ∑_m v(m)ᵀ B(m) (D_i v)(m)| ≤ (1 / 2) * (∑_{a, b} ‖Δ_i B_{ab}‖_∞) * ∑_c ‖v_c‖_{L²_h}²`. -/
lemma gridCentered_sum_by_parts5 {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (i : Fin 3)
    {B : Grid3 N → Matrix (Fin 5) (Fin 5) ℝ} (hB_sym : ∀ m : Grid3 N, (B m).IsSymm)
    (v : Grid3 N → Fin 5 → ℝ) :
    let dB : Grid3 N → Matrix (Fin 5) (Fin 5) ℝ :=
      fun m => Matrix.of fun a b => gridFwdDiff h i (fun n => B n a b) m
    (2 * ∑ m : Grid3 N,
      dotProduct (v m) ((B m).mulVec (fun c => gridCenDiff h i (fun n => v n c) m)) =
      - ∑ m : Grid3 N, dotProduct (v m) ((dB m).mulVec (v (m + gridBasis3 N i)))) ∧
    |h ^ 3 * ∑ m : Grid3 N,
      dotProduct (v m) ((B m).mulVec (fun c => gridCenDiff h i (fun n => v n c) m))| ≤
      (1 / 2 : ℝ) *
        (∑ a : Fin 5, ∑ b : Fin 5, gridSupNorm (gridFwdDiff h i (fun n => B n a b))) *
        (∑ c : Fin 5, gridL2Sq h (fun n => v n c)) := by
  intro dB
  let e := gridBasis3 N i
  have hid :
      2 * ∑ m : Grid3 N,
        dotProduct (v m) ((B m).mulVec (fun c => gridCenDiff h i (fun n => v n c) m)) =
      - ∑ m : Grid3 N, dotProduct (v m) ((dB m).mulVec (v (m + e))) := by
    have hsplit :
        2 * ∑ m : Grid3 N,
          dotProduct (v m) ((B m).mulVec (fun c => gridCenDiff h i (fun n => v n c) m)) =
        h⁻¹ * (∑ m : Grid3 N, dotProduct (v m) ((B m).mulVec (v (m + e)))) -
        h⁻¹ * (∑ m : Grid3 N, dotProduct (v m) ((B m).mulVec (v (m - e)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [dotProduct, Matrix.mulVec, gridCenDiff, e]
      simp only [Fin.sum_univ_five, div_eq_mul_inv]
      field_simp [hh.ne']
      ring
    have hshift :
        (∑ m : Grid3 N, dotProduct (v m) ((B m).mulVec (v (m - e)))) =
        ∑ m : Grid3 N, dotProduct (v m) ((B (m + e)).mulVec (v (m + e))) := by
      rw [← gridSum_shift_add
        (fun m => dotProduct (v m) ((B m).mulVec (v (m - e)))) e]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [add_sub_cancel_right]
      have hsym_m := hB_sym (m + e)
      dsimp only [dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_five]
      rw [hsym_m.apply 0 1, hsym_m.apply 0 2, hsym_m.apply 0 3, hsym_m.apply 0 4,
        hsym_m.apply 1 2, hsym_m.apply 1 3, hsym_m.apply 1 4,
        hsym_m.apply 2 3, hsym_m.apply 2 4, hsym_m.apply 3 4]
      ring
    rw [hsplit, hshift, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [dotProduct, Matrix.mulVec, dB, Matrix.of_apply, gridFwdDiff, e]
    simp only [Fin.sum_univ_five, div_eq_mul_inv]
    ring
  refine ⟨hid, ?_⟩
  have h1 :
      h ^ 3 * ∑ m : Grid3 N,
        dotProduct (v m) ((B m).mulVec (fun c => gridCenDiff h i (fun n => v n c) m)) =
      -(1 / 2 : ℝ) * (h ^ 3 * ∑ m : Grid3 N, dotProduct (v m) ((dB m).mulVec (v (m + e)))) := by
    linarith [congrArg ((1 / 2 : ℝ) * h ^ 3 * ·) hid]
  rw [h1, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num, mul_assoc (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  -- Expand over `a, b : Fin 5` and bound each `|h³ ∑ v_a(m) dB_{ab}(m) v_b(m+e)|`.
  have hexp :
      h ^ 3 * ∑ m : Grid3 N, dotProduct (v m) ((dB m).mulVec (v (m + e))) =
      ∑ a : Fin 5, ∑ b : Fin 5,
        h ^ 3 * ∑ m : Grid3 N, dB m a b * (v m a * v (m + e) b) := by
    dsimp only [dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hexp]
  let V_sq : ℝ := ∑ c : Fin 5, gridL2Sq h (fun n => v n c)
  have hV_nn : 0 ≤ V_sq := Finset.sum_nonneg fun c _ => gridL2Sq_nonneg hh.le _
  calc |∑ a : Fin 5, ∑ b : Fin 5,
          h ^ 3 * ∑ m : Grid3 N, dB m a b * (v m a * v (m + e) b)|
      ≤ ∑ a : Fin 5, ∑ b : Fin 5,
          |h ^ 3 * ∑ m : Grid3 N, dB m a b * (v m a * v (m + e) b)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 5, ∑ b : Fin 5,
          gridSupNorm (gridFwdDiff h i (fun n => B n a b)) * V_sq := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have hpt : ∀ m : Grid3 N,
            |dB m a b * (v m a * v (m + e) b)| ≤
              gridSupNorm (gridFwdDiff h i (fun n => B n a b)) *
                ((1 / 2 : ℝ) * ((v m a) ^ 2 + (v (m + e) b) ^ 2)) := by
          intro m
          rw [abs_mul]
          have hdB_le : |dB m a b| ≤ gridSupNorm (gridFwdDiff h i (fun n => B n a b)) :=
            abs_le_gridSupNorm (gridFwdDiff h i (fun n => B n a b)) m
          have hamgm : |v m a * v (m + e) b| ≤ (1 / 2 : ℝ) * ((v m a) ^ 2 + (v (m + e) b) ^ 2) := by
            rw [abs_le]
            exact ⟨by nlinarith [sq_nonneg (v m a + v (m + e) b)],
              by nlinarith [sq_nonneg (v m a - v (m + e) b)]⟩
          exact mul_le_mul hdB_le hamgm (abs_nonneg _)
            (gridSupNorm_nonneg (gridFwdDiff h i (fun n => B n a b)))
        have hsum_v :
            h ^ 3 * ∑ m : Grid3 N, (1 / 2 : ℝ) * ((v m a) ^ 2 + (v (m + e) b) ^ 2) ≤ V_sq := by
          have heq_s :
              h ^ 3 * ∑ m : Grid3 N, (1 / 2 : ℝ) * ((v m a) ^ 2 + (v (m + e) b) ^ 2) =
                (1 / 2 : ℝ) * (gridL2Sq h (fun n => v n a) + gridL2Sq h (fun n => v n b)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib,
              gridSum_shift_add (fun m => (v m b) ^ 2) e]
            dsimp only [gridL2Sq]; ring
          have ha_le : gridL2Sq h (fun n => v n a) ≤ V_sq :=
            Finset.single_le_sum (f := fun c => gridL2Sq h (fun n => v n c))
              (fun c _ => gridL2Sq_nonneg hh.le _) (Finset.mem_univ a)
          have hb_le : gridL2Sq h (fun n => v n b) ≤ V_sq :=
            Finset.single_le_sum (f := fun c => gridL2Sq h (fun n => v n c))
              (fun c _ => gridL2Sq_nonneg hh.le _) (Finset.mem_univ b)
          linarith [heq_s, ha_le, hb_le]
        calc |h ^ 3 * ∑ m : Grid3 N, dB m a b * (v m a * v (m + e) b)|
            ≤ h ^ 3 * ∑ m : Grid3 N, |dB m a b * (v m a * v (m + e) b)| := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg hh.le 3)]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hh.le 3)
          _ ≤ h ^ 3 * ∑ m : Grid3 N,
                gridSupNorm (gridFwdDiff h i (fun n => B n a b)) *
                  ((1 / 2 : ℝ) * ((v m a) ^ 2 + (v (m + e) b) ^ 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hpt m) (pow_nonneg hh.le 3)
          _ = gridSupNorm (gridFwdDiff h i (fun n => B n a b)) *
                (h ^ 3 * ∑ m : Grid3 N, (1 / 2 : ℝ) * ((v m a) ^ 2 + (v (m + e) b) ^ 2)) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ gridSupNorm (gridFwdDiff h i (fun n => B n a b)) * V_sq :=
              mul_le_mul_of_nonneg_left hsum_v (gridSupNorm_nonneg _)
    _ = (∑ a : Fin 5, ∑ b : Fin 5, gridSupNorm (gridFwdDiff h i (fun n => B n a b))) * V_sq := by
        simp only [← Finset.sum_mul]

/-! #### 3B. Discrete `3D` Periodic Sobolev Inequality Independent of Mesh Size `N` -/

/-- `1D` periodic telescoping + averaging bound on `ZMod N`:
for `L > 0` and `h = L / N`, every `f : ZMod N → ℝ` satisfies
`|f a| ≤ L⁻¹ * (h ∑_b |f b|) + h ∑_b |(f (b + 1) - f b) / h|`. -/
lemma zmod_sup_le_avg_add_diff {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L)
    (f : ZMod N → ℝ) (a : ZMod N) :
    let h : ℝ := L / (N : ℝ)
    |f a| ≤ L⁻¹ * (h * ∑ b : ZMod N, |f b|) +
      h * ∑ b : ZMod N, |(f (b + 1) - f b) / h| := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos hL hN_pos
  have hpair : ∀ b : ZMod N, |f a| ≤ |f b| + ∑ c : ZMod N, |f (c + 1) - f c| := by
    intro b
    let d : ℕ := (a - b).val
    have hd_lt : d < N := ZMod.val_lt (a - b)
    have htel : ∀ k : ℕ, k ≤ N →
        |f (b + (k : ZMod N)) - f b| ≤
          ∑ j ∈ Finset.range k, |f (b + ((j : ZMod N) + 1)) - f (b + (j : ZMod N))| := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ]
          have hcast : ((k + 1 : ℕ) : ZMod N) = (k : ZMod N) + 1 := by push_cast; rfl
          rw [hcast, ← add_assoc]
          have htri :
              |f (b + (k : ZMod N) + 1) - f b| ≤
                |f (b + (k : ZMod N)) - f b| +
                  |f (b + (k : ZMod N) + 1) - f (b + (k : ZMod N))| := by
            have heq :
                f (b + (k : ZMod N) + 1) - f b =
                  (f (b + (k : ZMod N)) - f b) +
                    (f (b + (k : ZMod N) + 1) - f (b + (k : ZMod N))) := by ring
            rw [heq]; exact abs_add_le _ _
          have hih := ih (Nat.le_of_succ_le hk)
          linarith [htri, hih]
    have hinj : ∀ j₁ ∈ Finset.range d, ∀ j₂ ∈ Finset.range d,
        b + (j₁ : ZMod N) = b + (j₂ : ZMod N) → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : (j₁ : ZMod N) = (j₂ : ZMod N) := add_left_cancel heq
      have hv1 : ((j₁ : ZMod N).val) = j₁ :=
        ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hj₁) hd_lt)
      have hv2 : ((j₂ : ZMod N).val) = j₂ :=
        ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hj₂) hd_lt)
      rw [← hv1, ← hv2, h1]
    have hsum_le :
        ∑ j ∈ Finset.range d, |f (b + ((j : ZMod N) + 1)) - f (b + (j : ZMod N))| ≤
          ∑ c : ZMod N, |f (c + 1) - f c| := by
      have himg :
          ∑ j ∈ Finset.range d, |f (b + ((j : ZMod N) + 1)) - f (b + (j : ZMod N))| =
            ∑ c ∈ (Finset.range d).image (fun j : ℕ => b + (j : ZMod N)),
              |f (c + 1) - f c| := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun j _ => by rw [add_assoc]
      rw [himg]
      exact Finset.sum_le_univ_sum_of_nonneg fun c => abs_nonneg _
    have hab_eq : b + (d : ZMod N) = a := by
      dsimp only [d]
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have h1 := le_trans (htel d hd_lt.le) hsum_le
    rw [hab_eq] at h1
    have h2 : |f a| ≤ |f b| + |f a - f b| := by
      have heq : f a = f b + (f a - f b) := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    linarith
  -- Sum `h * |f a| ≤ h * |f b| + h * ∑_c |f(c+1) - f c|` over all `b : ZMod N`.
  have hsum_b :
      ∑ _b : ZMod N, h * |f a| ≤
        ∑ b : ZMod N, (h * |f b| + h * ∑ c : ZMod N, |f (c + 1) - f c|) :=
    Finset.sum_le_sum fun b _ => by
      have hm := mul_le_mul_of_nonneg_left (hpair b) hh_pos.le
      linarith
  have hcard : ((Finset.univ : Finset (ZMod N)).card : ℝ) * h = L := by
    rw [Finset.card_univ, ZMod.card]
    dsimp only [h]
    field_simp [hN_pos.ne']
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_b
  have hlhs : ((Finset.univ : Finset (ZMod N)).card : ℝ) * (h * |f a|) = L * |f a| := by
    rw [← mul_assoc, hcard]
  have hrhs2 :
      ((Finset.univ : Finset (ZMod N)).card : ℝ) * (h * ∑ c : ZMod N, |f (c + 1) - f c|) =
        L * (h * ∑ c : ZMod N, |(f (c + 1) - f c) / h|) := by
    have hdiff_h :
        h * ∑ c : ZMod N, |(f (c + 1) - f c) / h| = ∑ c : ZMod N, |f (c + 1) - f c| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [abs_div, abs_of_pos hh_pos, mul_div_cancel₀ _ hh_pos.ne']
    rw [hdiff_h, ← mul_assoc, hcard]
  rw [hlhs, hrhs2] at hsum_b
  have hdiv := mul_le_mul_of_nonneg_left hsum_b (inv_nonneg.mpr hL.le)
  have hcancel1 : L⁻¹ * (L * |f a|) = |f a| := by field_simp [hL.ne']
  have hcancel2 :
      L⁻¹ * (h * ∑ b : ZMod N, |f b| + L * (h * ∑ c : ZMod N, |(f (c + 1) - f c) / h|)) =
        L⁻¹ * (h * ∑ b : ZMod N, |f b|) +
          h * ∑ c : ZMod N, |(f (c + 1) - f c) / h| := by
    field_simp [hL.ne']
  linarith

/-- The `8` binary cube multi-indices `σ ∈ {0, 1}³` (sublists of `[0, 1, 2]`, each of length `≤ 3`). -/
def cubeMultiIndices3 : Finset (List (Fin 3)) :=
  {[], [0], [1], [2], [1, 0], [2, 0], [2, 1], [2, 1, 0]}

lemma length_le_three_of_mem_cubeMultiIndices3 {σ : List (Fin 3)}
    (hσ : σ ∈ cubeMultiIndices3) : σ.length ≤ 3 := by
  dsimp only [cubeMultiIndices3] at hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Discrete `3D` Periodic Sobolev Inequality Independent of Mesh Size `N`
(`gridSupNorm_le_sobolev3`)**:
For `P_box > 0`, `N ≥ 1` (`[NeZero N]`), and `h = 2 * P_box / N`, every discrete field
`u : Grid3 N → ℝ` satisfies
`gridSupNorm u ≤ C_Sob * ∑ σ ∈ cubeMultiIndices3, gridL2Norm h (gridIterFwdDiff h σ u)`
with explicit mesh-independent constant
`C_Sob = max ((2 * P_box) ^ (3 / 2 : ℝ)) ((2 * P_box) ^ (-(3 / 2 : ℝ))) * (1 + (2 * P_box)⁻¹) ^ 3`
(simplified cleanly to `(1 + 2 * P_box + (2 * P_box)⁻¹) ^ 3`). -/
theorem gridSupNorm_le_sobolev3 {N : ℕ} [NeZero N] {P_box : ℝ} (hP : 0 < P_box)
    (u : Grid3 N → ℝ) :
    let L : ℝ := 2 * P_box
    let h : ℝ := L / (N : ℝ)
    let C_sob : ℝ := L ^ ((3 : ℝ) / 2) * (1 + L⁻¹) ^ 3
    gridSupNorm u ≤
      C_sob * ∑ σ ∈ cubeMultiIndices3, gridL2Norm h (gridIterFwdDiff h σ u) := by
  intro L h C_sob
  have hL : 0 < L := by dsimp only [L]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos hL hN_pos
  -- 1D directional step along coordinate `i : Fin 3` for any `v : Grid3 N → ℝ`:
  -- `∑_S |v| ≤ L⁻¹ (h ∑_{S_i} |v|) + h ∑_{S_i} |Δ_i v|`.
  have hstep_dir : ∀ (i : Fin 3) (v : Grid3 N → ℝ) (m : Grid3 N),
      |v m| ≤ L⁻¹ * (h * ∑ c : ZMod N, |v (Function.update m i c)|) +
        h * ∑ c : ZMod N, |gridFwdDiff h i v (Function.update m i c)| := by
    intro i v m
    let f : ZMod N → ℝ := fun c => v (Function.update m i c)
    have h1 := zmod_sup_le_avg_add_diff hL f (m i)
    have hfa : f (m i) = v m := by dsimp only [f]; rw [Function.update_eq_self]
    have hdiff : ∀ c : ZMod N,
        (f (c + 1) - f c) / h = gridFwdDiff h i v (Function.update m i c) := by
      intro c
      dsimp only [f, gridFwdDiff]
      have hupd : Function.update m i (c + 1) = Function.update m i c + gridBasis3 N i := by
        ext j
        by_cases hji : j = i
        · subst hji
          rw [Pi.add_apply, Function.update_self, Function.update_self, gridBasis3, Pi.single_eq_same]
        · rw [Pi.add_apply, Function.update_of_ne hji, Function.update_of_ne hji,
            gridBasis3, Pi.single_eq_of_ne hji, add_zero]
      rw [hupd]
    dsimp only at h1
    rw [hfa] at h1
    exact le_trans h1 (le_of_eq (by
      congr 2; exact Finset.sum_congr rfl fun c _ => by rw [hdiff c]))
  -- Apply `hstep_dir` in directions `0`, `1`, `2` successively to bound `|u a|` by `L¹_h` norms.
  have hl1_bound : ∀ a : Grid3 N,
      |u a| ≤ (1 + L⁻¹) ^ 3 *
        ∑ σ ∈ cubeMultiIndices3, (h ^ 3 * ∑ m : Grid3 N, |gridIterFwdDiff h σ u m|) := by
    intro a
    -- Direction 0 at `a`:
    have hd0 := hstep_dir 0 u a
    -- Direction 1 at `Function.update a 0 c0` for `v ∈ {u, Δ_0 u}`:
    have hd1 : ∀ (v : Grid3 N → ℝ) (c0 : ZMod N),
        |v (Function.update a 0 c0)| ≤
          (1 + L⁻¹) * h *
            ∑ c1 : ZMod N,
              (|v (Function.update (Function.update a 0 c0) 1 c1)| +
               |gridFwdDiff h 1 v (Function.update (Function.update a 0 c0) 1 c1)|) := by
      intro v c0
      have h1 := hstep_dir 1 v (Function.update a 0 c0)
      have hsum_nn1 : 0 ≤ ∑ c1 : ZMod N, |v (Function.update (Function.update a 0 c0) 1 c1)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsum_nn2 : 0 ≤ ∑ c1 : ZMod N,
          |gridFwdDiff h 1 v (Function.update (Function.update a 0 c0) 1 c1)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hLinv_nn : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
      rw [Finset.sum_add_distrib, mul_add]
      have hp1 : 0 ≤ h * ∑ c1 : ZMod N, |v (Function.update (Function.update a 0 c0) 1 c1)| :=
        mul_nonneg hh_pos.le hsum_nn1
      have hp2 : 0 ≤ L⁻¹ * (h * ∑ c1 : ZMod N,
          |gridFwdDiff h 1 v (Function.update (Function.update a 0 c0) 1 c1)|) :=
        mul_nonneg hLinv_nn (mul_nonneg hh_pos.le hsum_nn2)
      have h1' : L⁻¹ * (h * ∑ c1 : ZMod N, |v (Function.update (Function.update a 0 c0) 1 c1)|) ≤
          (1 + L⁻¹) * h * ∑ c1 : ZMod N, |v (Function.update (Function.update a 0 c0) 1 c1)| := by
        linarith [hp1]
      have h2' : h * ∑ c1 : ZMod N,
          |gridFwdDiff h 1 v (Function.update (Function.update a 0 c0) 1 c1)| ≤
          (1 + L⁻¹) * h * ∑ c1 : ZMod N,
            |gridFwdDiff h 1 v (Function.update (Function.update a 0 c0) 1 c1)| := by
        have heq : (1 + L⁻¹) * h * ∑ c1 : ZMod N,
            |gridFwdDiff h 1 v (Function.update (Function.update a 0 c0) 1 c1)| =
            h * (∑ c1 : ZMod N, |gridFwdDiff h 1 v (Function.update (Function.update a 0 c0) 1 c1)|) +
            L⁻¹ * (h * ∑ c1 : ZMod N, |gridFwdDiff h 1 v (Function.update (Function.update a 0 c0) 1 c1)|) := by
          ring
        linarith [heq, hp2]
      linarith [h1, h1', h2']
    -- Direction 2 at `(c0, c1)` for any `w`:
    have hd2 : ∀ (w : Grid3 N → ℝ) (c0 c1 : ZMod N),
        let p01 := Function.update (Function.update a 0 c0) 1 c1
        |w p01| ≤ (1 + L⁻¹) * h *
          ∑ c2 : ZMod N,
            (|w (Function.update p01 2 c2)| + |gridFwdDiff h 2 w (Function.update p01 2 c2)|) := by
      intro w c0 c1 p01
      have h1 := hstep_dir 2 w p01
      have hsum_nn1 : 0 ≤ ∑ c2 : ZMod N, |w (Function.update p01 2 c2)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsum_nn2 : 0 ≤ ∑ c2 : ZMod N, |gridFwdDiff h 2 w (Function.update p01 2 c2)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hLinv_nn : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
      rw [Finset.sum_add_distrib, mul_add]
      have hp1 : 0 ≤ h * ∑ c2 : ZMod N, |w (Function.update p01 2 c2)| :=
        mul_nonneg hh_pos.le hsum_nn1
      have hp2 : 0 ≤ L⁻¹ * (h * ∑ c2 : ZMod N, |gridFwdDiff h 2 w (Function.update p01 2 c2)|) :=
        mul_nonneg hLinv_nn (mul_nonneg hh_pos.le hsum_nn2)
      have h1' : L⁻¹ * (h * ∑ c2 : ZMod N, |w (Function.update p01 2 c2)|) ≤
          (1 + L⁻¹) * h * ∑ c2 : ZMod N, |w (Function.update p01 2 c2)| := by
        linarith [hp1]
      have h2' : h * ∑ c2 : ZMod N, |gridFwdDiff h 2 w (Function.update p01 2 c2)| ≤
          (1 + L⁻¹) * h * ∑ c2 : ZMod N, |gridFwdDiff h 2 w (Function.update p01 2 c2)| := by
        have heq : (1 + L⁻¹) * h * ∑ c2 : ZMod N, |gridFwdDiff h 2 w (Function.update p01 2 c2)| =
            h * (∑ c2 : ZMod N, |gridFwdDiff h 2 w (Function.update p01 2 c2)|) +
            L⁻¹ * (h * ∑ c2 : ZMod N, |gridFwdDiff h 2 w (Function.update p01 2 c2)|) := by
          ring
        linarith [heq, hp2]
      linarith [h1, h1', h2']
    -- Triple sum identity `∑ c0, ∑ c1, ∑ c2, F (update (update (update a 0 c0) 1 c1) 2 c2) = ∑ m : Grid3 N, F m`.
    have htriple_sum : ∀ F : Grid3 N → ℝ,
        (∑ c0 : ZMod N, ∑ c1 : ZMod N, ∑ c2 : ZMod N,
          F (Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2)) =
        ∑ m : Grid3 N, F m := by
      intro F
      let e3 : (ZMod N × ZMod N × ZMod N) ≃ Grid3 N :=
        { toFun := fun t => Function.update (Function.update (Function.update a 0 t.1) 1 t.2.1) 2 t.2.2
          invFun := fun m => (m 0, m 1, m 2)
          left_inv := fun ⟨c0, c1, c2⟩ => by
            apply Prod.ext
            · dsimp only
              rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
                Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self]
            · apply Prod.ext
              · dsimp only
                rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
              · dsimp only; rw [Function.update_self]
          right_inv := fun m => by
            ext k; fin_cases k
            · change Function.update (Function.update (Function.update a 0 (m 0)) 1 (m 1)) 2 (m 2) 0 = m 0
              rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
                Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self]
            · change Function.update (Function.update (Function.update a 0 (m 0)) 1 (m 1)) 2 (m 2) 1 = m 1
              rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
            · change Function.update (Function.update (Function.update a 0 (m 0)) 1 (m 1)) 2 (m 2) 2 = m 2
              rw [Function.update_self] }
      rw [← Fintype.sum_equiv e3 _ F (fun _ => rfl)]
      simp_rw [Fintype.sum_prod_type]
      rfl
    -- Apply 2D bound to any `v : Grid3 N → ℝ` summed over `c0`:
    have h2d_on : ∀ v : Grid3 N → ℝ,
        h * ∑ c0 : ZMod N, |v (Function.update a 0 c0)| ≤
          (1 + L⁻¹) ^ 2 * h ^ 3 *
            ((∑ m : Grid3 N, |v m|) +
             (∑ m : Grid3 N, |gridFwdDiff h 1 v m|) +
             (∑ m : Grid3 N, |gridFwdDiff h 2 v m|) +
             (∑ m : Grid3 N, |gridFwdDiff h 2 (gridFwdDiff h 1 v) m|)) := by
      intro v
      have h_each_c0 : ∀ c0 : ZMod N,
          |v (Function.update a 0 c0)| ≤
            (1 + L⁻¹) ^ 2 * h ^ 2 *
              ∑ c1 : ZMod N, ∑ c2 : ZMod N,
                let q := Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2
                (|v q| + |gridFwdDiff h 2 v q| +
                 |gridFwdDiff h 1 v q| + |gridFwdDiff h 2 (gridFwdDiff h 1 v) q|) := by
        intro c0
        have h_c1 : ∀ c1 : ZMod N,
            |v (Function.update (Function.update a 0 c0) 1 c1)| +
              |gridFwdDiff h 1 v (Function.update (Function.update a 0 c0) 1 c1)| ≤
            (1 + L⁻¹) * h *
              ∑ c2 : ZMod N,
                let q := Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2
                (|v q| + |gridFwdDiff h 2 v q| +
                 |gridFwdDiff h 1 v q| + |gridFwdDiff h 2 (gridFwdDiff h 1 v) q|) := by
          intro c1
          have ha2 := hd2 v c0 c1
          have hb2 := hd2 (gridFwdDiff h 1 v) c0 c1
          have hcomb :
              (∑ c2 : ZMod N,
                (|v (Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2)| +
                 |gridFwdDiff h 2 v
                    (Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2)|)) +
              (∑ c2 : ZMod N,
                (|gridFwdDiff h 1 v
                    (Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2)| +
                 |gridFwdDiff h 2 (gridFwdDiff h 1 v)
                    (Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2)|)) =
              ∑ c2 : ZMod N,
                (|v (Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2)| +
                 |gridFwdDiff h 2 v
                    (Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2)| +
                 |gridFwdDiff h 1 v
                    (Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2)| +
                 |gridFwdDiff h 2 (gridFwdDiff h 1 v)
                    (Function.update (Function.update (Function.update a 0 c0) 1 c1) 2 c2)|) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c2 _ => by ring
          linarith [ha2, hb2,
            congrArg (((1 + L⁻¹) * h) * ·) hcomb]
        have hc0_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod N)))
          fun (c1 : ZMod N) _ => h_c1 c1
        rw [← Finset.mul_sum] at hc0_sum
        have hm := mul_le_mul_of_nonneg_left hc0_sum
          (by positivity : 0 ≤ (1 + L⁻¹) * h)
        exact le_trans (hd1 v c0) (by
          convert hm using 1; ring)
      have htot := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod N)))
          fun (c0 : ZMod N) _ => h_each_c0 c0) hh_pos.le
      rw [← Finset.mul_sum] at htot
      refine le_trans htot (le_of_eq ?_)
      have hts := htriple_sum (fun q =>
        |v q| + |gridFwdDiff h 2 v q| +
        |gridFwdDiff h 1 v q| + |gridFwdDiff h 2 (gridFwdDiff h 1 v) q|)
      rw [hts, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have h0_le :
        |u a| ≤ (1 + L⁻¹) *
          ((h * ∑ c0 : ZMod N, |u (Function.update a 0 c0)|) +
           (h * ∑ c0 : ZMod N, |gridFwdDiff h 0 u (Function.update a 0 c0)|)) := by
      have hnn1 : 0 ≤ h * ∑ c0 : ZMod N, |u (Function.update a 0 c0)| :=
        mul_nonneg hh_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hnn2 : 0 ≤ h * ∑ c0 : ZMod N, |gridFwdDiff h 0 u (Function.update a 0 c0)| :=
        mul_nonneg hh_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hLinv_nn : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
      nlinarith [hd0, hnn1, hnn2, hLinv_nn]
    have hu_2d := h2d_on u
    have hdu_2d := h2d_on (gridFwdDiff h 0 u)
    have hcomb0 := mul_le_mul_of_nonneg_left (add_le_add hu_2d hdu_2d)
      (by positivity : 0 ≤ 1 + L⁻¹)
    refine le_trans h0_le (le_trans hcomb0 (le_of_eq ?_))
    dsimp only [cubeMultiIndices3]
    -- Expand `∑ σ ∈ {[], [0], [1], [2], [1, 0], [2, 0], [2, 1], [2, 1, 0]}` since all 8 lists are distinct.
    have hsum8 :
        (∑ σ ∈ ({[], [0], [1], [2], [1, 0], [2, 0], [2, 1], [2, 1, 0]} : Finset (List (Fin 3))),
          (h ^ 3 * ∑ m : Grid3 N, |gridIterFwdDiff h σ u m|)) =
        (h ^ 3 * ∑ m : Grid3 N, |u m|) +
        (h ^ 3 * ∑ m : Grid3 N, |gridFwdDiff h 0 u m|) +
        (h ^ 3 * ∑ m : Grid3 N, |gridFwdDiff h 1 u m|) +
        (h ^ 3 * ∑ m : Grid3 N, |gridFwdDiff h 2 u m|) +
        (h ^ 3 * ∑ m : Grid3 N, |gridFwdDiff h 1 (gridFwdDiff h 0 u) m|) +
        (h ^ 3 * ∑ m : Grid3 N, |gridFwdDiff h 2 (gridFwdDiff h 0 u) m|) +
        (h ^ 3 * ∑ m : Grid3 N, |gridFwdDiff h 2 (gridFwdDiff h 1 u) m|) +
        (h ^ 3 * ∑ m : Grid3 N, |gridFwdDiff h 2 (gridFwdDiff h 1 (gridFwdDiff h 0 u)) m|) := by
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      dsimp only [gridIterFwdDiff]
      ring
    rw [hsum8]
    ring
  -- Convert each discrete `L¹_h` norm into `L^{3/2} * ‖·‖_{L²_h}` via `gridInner_abs_le_l2` against `1`.
  have hl1_to_l2 : ∀ v : Grid3 N → ℝ,
      h ^ 3 * ∑ m : Grid3 N, |v m| ≤ L ^ ((3 : ℝ) / 2) * gridL2Norm h v := by
    intro v
    have hcs := gridInner_abs_le_l2 hh_pos.le (fun _ => (1 : ℝ)) (fun m => |v m|)
    have hlhs : |h ^ 3 * ∑ m : Grid3 N, (1 : ℝ) * (|v m|)| = h ^ 3 * ∑ m : Grid3 N, |v m| := by
      simp only [one_mul]
      exact abs_of_nonneg (mul_nonneg (pow_nonneg hh_pos.le 3)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have h1_l2 : gridL2Norm h (fun _ : Grid3 N => (1 : ℝ)) = L ^ ((3 : ℝ) / 2) := by
      dsimp only [gridL2Norm, gridL2Sq]
      simp only [one_pow, Finset.sum_const, Finset.card_univ, gridCard_eq, nsmul_eq_mul, mul_one]
      have hvol : h ^ 3 * ((N ^ 3 : ℕ) : ℝ) = L ^ 3 := by
        push_cast
        dsimp only [h]
        field_simp [hN_pos.ne']
      rw [hvol]
      have hrp : L ^ ((3 : ℝ) / 2) = Real.sqrt (L ^ 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 3, ← Real.rpow_mul hL.le]
        norm_num
      exact hrp.symm
    have hv_abs_l2 : gridL2Norm h (fun m => |v m|) = gridL2Norm h v := by
      dsimp only [gridL2Norm, gridL2Sq]
      simp only [sq_abs]
    rw [hlhs, h1_l2, hv_abs_l2] at hcs
    exact hcs
  refine gridSupNorm_le_iff.mpr fun a => ?_
  calc |u a|
      ≤ (1 + L⁻¹) ^ 3 *
          ∑ σ ∈ cubeMultiIndices3, (h ^ 3 * ∑ m : Grid3 N, |gridIterFwdDiff h σ u m|) :=
        hl1_bound a
    _ ≤ (1 + L⁻¹) ^ 3 *
          ∑ σ ∈ cubeMultiIndices3,
            (L ^ ((3 : ℝ) / 2) * gridL2Norm h (gridIterFwdDiff h σ u)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun σ _ => hl1_to_l2 (gridIterFwdDiff h σ u))
          (by positivity)
    _ = C_sob * ∑ σ ∈ cubeMultiIndices3, gridL2Norm h (gridIterFwdDiff h σ u) := by
        rw [← Finset.mul_sum]; dsimp only [C_sob]; ring

/-! #### 3C. Physical Mesh Sampling of `(2 * P_box)`-Periodic Smooth Fields and Uniform Initial Bounds -/

/-- Physical spatial coordinate `x(m) ∈ [-P_box, P_box)³` of a node `m ∈ Grid3 N`
(`x_k(m) = -P_box + (m_k.val) * (2 * P_box / N)`). -/
def gridPoint3 (P_box : ℝ) (N : ℕ) (m : Grid3 N) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun k =>
    -P_box + ((m k).val : ℝ) * (2 * P_box / (N : ℝ))

@[simp]
lemma gridPoint3_apply (P_box : ℝ) (N : ℕ) (m : Grid3 N) (k : Fin 3) :
    gridPoint3 P_box N m k = -P_box + ((m k).val : ℝ) * (2 * P_box / (N : ℝ)) := rfl

/-- Sample a continuous spatial function `F : Vec3 → ℝ` onto `Grid3 N`. -/
def gridSample3 (P_box : ℝ) (N : ℕ) (F : Vec3 → ℝ) (m : Grid3 N) : ℝ :=
  F (gridPoint3 P_box N m)

/-- Directional spatial partial derivative `(∂_{x_i} F)(x)` on `Vec3`. -/
def pderivVec3 (i : Fin 3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ F x (basisVec3 i)

/-- Iterated spatial partial derivative `∂^α F` on `Vec3` (`α : List (Fin 3)`). -/
def iterDerivVec3 : List (Fin 3) → (Vec3 → ℝ) → (Vec3 → ℝ)
  | [], F => F
  | i :: α, F => pderivVec3 i (iterDerivVec3 α F)

/-- Continuous spatial forward difference `(Δ_{h, i} F)(x) = (F(x + h e_i) - F(x)) / h` on `Vec3`. -/
def contFwdDiff3 (h : ℝ) (i : Fin 3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (F (x + h • basisVec3 i) - F x) / h

/-- Iterated continuous spatial forward difference `Δ_h^α F` on `Vec3`. -/
def contIterFwdDiff3 (h : ℝ) : List (Fin 3) → (Vec3 → ℝ) → (Vec3 → ℝ)
  | [], F => F
  | i :: α, F => contFwdDiff3 h i (contIterFwdDiff3 h α F)

/-- Sampling a `(2 * P_box)`-periodic function `F : Vec3 → ℝ` commutes with `gridFwdDiff` and
`contFwdDiff3` across every node (including periodic wrap-around!). -/
lemma gridIterFwdDiff_sample_eq {N : ℕ} [NeZero N] (P_box : ℝ)
    (α : List (Fin 3)) {F : Vec3 → ℝ}
    (hper : ∀ (x : Vec3) (k : Fin 3), F (x + (2 * P_box) • basisVec3 k) = F x) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    gridIterFwdDiff h α (gridSample3 P_box N F) =
      gridSample3 P_box N (contIterFwdDiff3 h α F) := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ge1 : 1 ≤ N := NeZero.pos N
  -- Single-step periodicity + shift lemma for any `(2 * P_box)`-periodic `G`.
  have hstep : ∀ {G : Vec3 → ℝ},
      (∀ (x : Vec3) (k : Fin 3), G (x + (2 * P_box) • basisVec3 k) = G x) →
      ∀ i : Fin 3,
        (∀ (x : Vec3) (k : Fin 3),
          contFwdDiff3 h i G (x + (2 * P_box) • basisVec3 k) = contFwdDiff3 h i G x) ∧
        gridFwdDiff h i (gridSample3 P_box N G) = gridSample3 P_box N (contFwdDiff3 h i G) := by
    intro G hG_per i
    refine ⟨fun x k => ?_, ?_⟩
    · dsimp only [contFwdDiff3]
      have hcomm : x + (2 * P_box) • basisVec3 k + h • basisVec3 i =
          (x + h • basisVec3 i) + (2 * P_box) • basisVec3 k := by abel
      rw [hcomm, hG_per (x + h • basisVec3 i) k, hG_per x k]
    · funext m
      dsimp only [gridFwdDiff, gridSample3, contFwdDiff3]
      congr 2
      -- Compare `gridPoint3 P_box N (m + gridBasis3 N i)` with `gridPoint3 P_box N m + h • basisVec3 i`.
      by_cases hwrap : (m i).val + 1 < N
      · have hpt : gridPoint3 P_box N (m + gridBasis3 N i) =
            gridPoint3 P_box N m + h • basisVec3 i := by
          ext k
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            basisVec3_apply_eq, gridPoint3_apply]
          by_cases hki : k = i
          · subst hki
            have hmk : (m + gridBasis3 N k) k = m k + 1 := by
              rw [Pi.add_apply, gridBasis3, Pi.single_eq_same]
            have hcast_mk : (m k + 1 : ZMod N) = (((m k).val + 1 : ℕ) : ZMod N) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            have hval : ((m k + 1 : ZMod N).val) = (m k).val + 1 := by
              rw [hcast_mk]; exact ZMod.val_natCast_of_lt hwrap
            rw [hmk, hval]
            simp only [↓reduceIte, mul_one]
            push_cast
            dsimp only [h]; ring
          · have hmk : (m + gridBasis3 N i) k = m k := by
              rw [Pi.add_apply, gridBasis3, Pi.single_eq_of_ne hki, add_zero]
            rw [hmk]
            simp [hki]
        rw [hpt]
      · -- Wrap-around case `(m i).val + 1 = N`, so `m i + 1 = 0` in `ZMod N`.
        have hmi_lt : (m i).val < N := ZMod.val_lt (m i)
        have hmi_eq : (m i).val + 1 = N := by omega
        have hpt : gridPoint3 P_box N (m + gridBasis3 N i) + (2 * P_box) • basisVec3 i =
            gridPoint3 P_box N m + h • basisVec3 i := by
          ext k
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            basisVec3_apply_eq, gridPoint3_apply]
          by_cases hki : k = i
          · subst hki
            have hmk : (m + gridBasis3 N k) k = m k + 1 := by
              rw [Pi.add_apply, gridBasis3, Pi.single_eq_same]
            have hzero : m k + 1 = (0 : ZMod N) := by
              have h1 : (((m k).val + 1 : ℕ) : ZMod N) = (N : ZMod N) := by rw [hmi_eq]
              push_cast at h1
              rwa [ZMod.natCast_zmod_val, ZMod.natCast_self] at h1
            rw [hmk, hzero, ZMod.val_zero, Nat.cast_zero, zero_mul]
            simp only [↓reduceIte, mul_one]
            have hN_cast : ((m k).val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hmi_eq
            have hNh : ((m k).val : ℝ) * h + h = 2 * P_box := by
              calc ((m k).val : ℝ) * h + h = (((m k).val : ℝ) + 1) * h := by ring
                _ = (N : ℝ) * (2 * P_box / (N : ℝ)) := by rw [hN_cast]
                _ = 2 * P_box := mul_div_cancel₀ _ hN_pos.ne'
            dsimp only [h] at hNh ⊢
            linarith [hNh]
          · have hmk : (m + gridBasis3 N i) k = m k := by
              rw [Pi.add_apply, gridBasis3, Pi.single_eq_of_ne hki, add_zero]
            rw [hmk]
            simp [hki]
        rw [← hG_per (gridPoint3 P_box N (m + gridBasis3 N i)) i, hpt]
  -- Induct on `α`, tracking `(2 * P_box)`-periodicity of `contIterFwdDiff3 h α F`.
  suffices hboth :
      (∀ (x : Vec3) (k : Fin 3),
        contIterFwdDiff3 h α F (x + (2 * P_box) • basisVec3 k) = contIterFwdDiff3 h α F x) ∧
      gridIterFwdDiff h α (gridSample3 P_box N F) =
        gridSample3 P_box N (contIterFwdDiff3 h α F) from hboth.2
  induction α with
  | nil => exact ⟨hper, rfl⟩
  | cons i α ih =>
      obtain ⟨hper_α, heq_α⟩ := ih
      obtain ⟨hper_next, heq_next⟩ := hstep hper_α i
      refine ⟨hper_next, ?_⟩
      dsimp only [gridIterFwdDiff, contIterFwdDiff3]
      rw [heq_α, heq_next]

/-- Uniform mesh-independent initial difference bound: for any `C^∞` `(2 * P_box)`-periodic
spatial function `F : Vec3 → ℝ` and any multi-index `α : List (Fin 3)`, if
`|iterDerivVec3 α F x| ≤ M` for all `x : Vec3`, then for every `N ≥ 1` (`[NeZero N]`) and
`h = 2 * P_box / N`:
`gridSupNorm (gridIterFwdDiff h α (gridSample3 P_box N F)) ≤ M` and
`gridL2Norm h (gridIterFwdDiff h α (gridSample3 P_box N F)) ≤ (2 * P_box) ^ (3 / 2 : ℝ) * M`. -/
lemma gridIterFwdDiff_sample_bounds {N : ℕ} [NeZero N] {P_box : ℝ} (hP : 0 < P_box)
    (α : List (Fin 3)) {F : Vec3 → ℝ} (hF_cd : ContDiff ℝ (⊤ : ℕ∞) F)
    (hper : ∀ (x : Vec3) (k : Fin 3), F (x + (2 * P_box) • basisVec3 k) = F x)
    {M : ℝ} (hbd : ∀ x : Vec3, |iterDerivVec3 α F x| ≤ M) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    gridSupNorm (gridIterFwdDiff h α (gridSample3 P_box N F)) ≤ M ∧
    gridL2Norm h (gridIterFwdDiff h α (gridSample3 P_box N F)) ≤
      (2 * P_box) ^ ((3 : ℝ) / 2) * M := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hiter_cd_all : ∀ (δ : List (Fin 3)) {H : Vec3 → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) H → ContDiff ℝ (⊤ : ℕ∞) (iterDerivVec3 δ H) := by
    intro δ
    induction δ with
    | nil => intro H hH; exact hH
    | cons k δ ih_δ =>
        intro H hH
        dsimp only [iterDerivVec3, pderivVec3]
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.comp
          ((ih_δ hH).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  -- Prove `|contIterFwdDiff3 h α F x| ≤ M` for all `x : Vec3` by induction on `α`.
  have hcont_bd : ∀ (β : List (Fin 3)) {G : Vec3 → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) G →
      (∀ x : Vec3, |iterDerivVec3 β G x| ≤ M) →
      ∀ x : Vec3, |contIterFwdDiff3 h β G x| ≤ M := by
    intro β
    induction β with
    | nil => intro G _ hG x; exact hG x
    | cons i β ih =>
        intro G hG_cd hG_bd x
        have hcomm_base : ∀ (γ : List (Fin 3)) (H : Vec3 → ℝ),
            contFwdDiff3 h i (contIterFwdDiff3 h γ H) =
              contIterFwdDiff3 h γ (contFwdDiff3 h i H) := by
          intro γ
          induction γ with
          | nil => intro _; rfl
          | cons j γ ih_γ =>
              intro H
              dsimp only [contIterFwdDiff3]
              rw [← ih_γ H]
              funext y
              dsimp only [contFwdDiff3]
              have hadd : y + h • basisVec3 i + h • basisVec3 j =
                  y + h • basisVec3 j + h • basisVec3 i := by abel
              rw [hadd]; ring
        change |contFwdDiff3 h i (contIterFwdDiff3 h β G) x| ≤ M
        rw [hcomm_base β G]
        have hcd_cfd : ContDiff ℝ (⊤ : ℕ∞) (contFwdDiff3 h i G) := by
          unfold contFwdDiff3
          exact ((hG_cd.comp (contDiff_id.add contDiff_const)).sub hG_cd).div_const h
        have hpderiv_cfd : ∀ (j : Fin 3) {H : Vec3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) H →
            pderivVec3 j (contFwdDiff3 h i H) = contFwdDiff3 h i (pderivVec3 j H) := by
          intro j H hH_cd
          funext y
          unfold pderivVec3 contFwdDiff3
          have hd1 : DifferentiableAt ℝ H (y + h • basisVec3 i) :=
            hH_cd.differentiable (by simp) _
          have hd2 : DifferentiableAt ℝ H y := hH_cd.differentiable (by simp) _
          have htr : HasFDerivAt (fun z : Vec3 => H (z + h • basisVec3 i))
              ((fderiv ℝ H (y + h • basisVec3 i)).comp (ContinuousLinearMap.id ℝ Vec3)) y := by
            have hc := HasFDerivAt.comp y hd1.hasFDerivAt
              ((hasFDerivAt_id y).add_const (h • basisVec3 i))
            exact hc
          have hfn_div : (fun z : Vec3 => (H (z + h • basisVec3 i) - H z) / h) =
              fun z : Vec3 => h⁻¹ * (H (z + h • basisVec3 i) - H z) := by
            funext z; ring
          have hsub : HasFDerivAt (fun z : Vec3 => h⁻¹ * (H (z + h • basisVec3 i) - H z))
              (h⁻¹ • (((fderiv ℝ H (y + h • basisVec3 i)).comp
                (ContinuousLinearMap.id ℝ Vec3)) - fderiv ℝ H y)) y :=
            (htr.fun_sub hd2.hasFDerivAt).const_mul (h⁻¹)
          rw [hfn_div, hsub.fderiv]
          simp only [_root_.smul_apply, _root_.sub_apply,
            ContinuousLinearMap.comp_id, smul_eq_mul]
          ring
        have hiter_cfd : ∀ (γ : List (Fin 3)),
            iterDerivVec3 γ (contFwdDiff3 h i G) = contFwdDiff3 h i (iterDerivVec3 γ G) := by
          intro γ
          induction γ with
          | nil => rfl
          | cons j γ ih_γ =>
              dsimp only [iterDerivVec3]
              rw [ih_γ, hpderiv_cfd j (hiter_cd_all γ hG_cd)]
        refine ih hcd_cfd (fun y => ?_) x
        rw [hiter_cfd β]
        let J : Vec3 → ℝ := iterDerivVec3 β G
        have hJ_cd : ContDiff ℝ (⊤ : ℕ∞) J := hiter_cd_all β hG_cd
        -- 1D Mean Value bound on `t ∈ [0, h] ↦ J (y + t • basisVec3 i)`.
        let φ : ℝ → ℝ := fun t => J (y + t • basisVec3 i)
        have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (pderivVec3 i J (y + t • basisVec3 i)) t := by
          intro t
          have hdJ : DifferentiableAt ℝ J (y + t • basisVec3 i) :=
            hJ_cd.differentiable (by simp) _
          have hcurve : HasDerivAt (fun τ : ℝ => y + τ • basisVec3 i) (basisVec3 i) t := by
            have h1 : HasDerivAt (fun τ : ℝ => τ • basisVec3 i) ((1 : ℝ) • basisVec3 i) t :=
              (hasDerivAt_id' t).smul_const (basisVec3 i)
            rw [one_smul] at h1
            exact h1.const_add y
          exact hdJ.hasFDerivAt.comp_hasDerivAt t hcurve
        have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := φ) (C := M) (s := Icc (0 : ℝ) h)
          (fun t _ => (hφ_deriv t).hasDerivWithinAt)
          (fun t _ => by rw [Real.norm_eq_abs]; exact hG_bd (y + t • basisVec3 i))
          (convex_Icc 0 h) ⟨le_rfl, hh_pos.le⟩ ⟨hh_pos.le, le_rfl⟩
        dsimp only [φ] at hlip
        rw [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hh_pos] at hlip
        dsimp only [contFwdDiff3, J]
        rw [abs_div, abs_of_pos hh_pos]
        exact (div_le_iff₀ hh_pos).mpr (by linarith [hlip])
  have hsup : gridSupNorm (gridIterFwdDiff h α (gridSample3 P_box N F)) ≤ M := by
    rw [gridIterFwdDiff_sample_eq P_box α hper]
    exact gridSupNorm_le_iff.mpr fun m => hcont_bd α hF_cd hbd (gridPoint3 P_box N m)
  refine ⟨hsup, ?_⟩
  have h1 := gridL2Norm_pointwise_mul_le hh_pos.le
    (gridIterFwdDiff h α (gridSample3 P_box N F)) (fun _ => (1 : ℝ))
  simp only [mul_one] at h1
  have h1_l2 : gridL2Norm h (fun _ : Grid3 N => (1 : ℝ)) = (2 * P_box) ^ ((3 : ℝ) / 2) := by
    dsimp only [gridL2Norm, gridL2Sq]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, gridCard_eq, nsmul_eq_mul, mul_one]
    have hvol : h ^ 3 * ((N ^ 3 : ℕ) : ℝ) = (2 * P_box) ^ 3 := by
      push_cast
      dsimp only [h]
      field_simp [hN_pos.ne']
    rw [hvol, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * P_box) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h1_l2] at h1
  calc gridL2Norm h (gridIterFwdDiff h α (gridSample3 P_box N F))
      ≤ gridSupNorm (gridIterFwdDiff h α (gridSample3 P_box N F)) *
          (2 * P_box) ^ ((3 : ℝ) / 2) := h1
    _ ≤ M * (2 * P_box) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hsup (Real.rpow_nonneg (by positivity) _)
    _ = (2 * P_box) ^ ((3 : ℝ) / 2) * M := mul_comm _ _

/-! ### 4. Tame Discrete Sobolev Algebra: Products, Advection Commutators, and Matrix Inverses -/

/-- Exact `Finset` of all spatial multi-indices `α : List (Fin 3)` of length `k`. -/
def multiIndicesExact3 : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | k + 1 =>
    (Finset.univ : Finset (Fin 3)).biUnion fun i =>
      (multiIndicesExact3 k).image (fun α => i :: α)

/-- Exact `Finset` of all spatial multi-indices `α : List (Fin 3)` of length `≤ k`. -/
def multiIndicesUpTo3 (k : ℕ) : Finset (List (Fin 3)) :=
  (Finset.range (k + 1)).biUnion multiIndicesExact3

lemma mem_multiIndicesExact3_iff {k : ℕ} {α : List (Fin 3)} :
    α ∈ multiIndicesExact3 k ↔ α.length = k := by
  induction k generalizing α with
  | zero =>
      dsimp only [multiIndicesExact3]
      simp [List.length_eq_zero_iff]
  | succ k ih =>
      dsimp only [multiIndicesExact3]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, β, hβ, rfl⟩
        simp [ih.mp hβ]
      · intro hlen
        cases α with
        | nil => simp at hlen
        | cons i β =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact ⟨i, β, ih.mpr hlen, rfl⟩

lemma mem_multiIndicesUpTo3_iff {k : ℕ} {α : List (Fin 3)} :
    α ∈ multiIndicesUpTo3 k ↔ α.length ≤ k := by
  dsimp only [multiIndicesUpTo3]
  simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, mem_multiIndicesExact3_iff]
  exact ⟨fun ⟨r, hr, hlen⟩ => hlen ▸ hr, fun hle => ⟨α.length, hle, rfl⟩⟩

lemma multiIndicesUpTo3_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    multiIndicesUpTo3 k₁ ⊆ multiIndicesUpTo3 k₂ := by
  intro α hα
  exact mem_multiIndicesUpTo3_iff.mpr (le_trans (mem_multiIndicesUpTo3_iff.mp hα) hle)

/-- Discrete `H^k_h` norm `∑_{|α| ≤ k} ‖Δ^α u‖_{L²_h}` on `Grid3 N`. -/
def gridSobolevNorm {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (u : Grid3 N → ℝ) : ℝ :=
  ∑ α ∈ multiIndicesUpTo3 k, gridL2Norm h (gridIterFwdDiff h α u)

/-- Discrete `W^{k, ∞}_h` norm `∑_{|α| ≤ k} ‖Δ^α u‖_∞` on `Grid3 N`. -/
def gridDiffSupNorm {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (u : Grid3 N → ℝ) : ℝ :=
  ∑ α ∈ multiIndicesUpTo3 k, gridSupNorm (gridIterFwdDiff h α u)

lemma gridSobolevNorm_nonneg {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (u : Grid3 N → ℝ) :
    0 ≤ gridSobolevNorm h k u :=
  Finset.sum_nonneg fun α _ => gridL2Norm_nonneg h (gridIterFwdDiff h α u)

lemma gridDiffSupNorm_nonneg {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (u : Grid3 N → ℝ) :
    0 ≤ gridDiffSupNorm h k u :=
  Finset.sum_nonneg fun α _ => gridSupNorm_nonneg (gridIterFwdDiff h α u)

lemma gridSobolevNorm_mono {N : ℕ} [NeZero N] (h : ℝ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (u : Grid3 N → ℝ) :
    gridSobolevNorm h k₁ u ≤ gridSobolevNorm h k₂ u :=
  Finset.sum_le_sum_of_subset_of_nonneg (multiIndicesUpTo3_mono hle)
    fun α _ _ => gridL2Norm_nonneg h (gridIterFwdDiff h α u)

lemma gridDiffSupNorm_mono {N : ℕ} [NeZero N] (h : ℝ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (u : Grid3 N → ℝ) :
    gridDiffSupNorm h k₁ u ≤ gridDiffSupNorm h k₂ u :=
  Finset.sum_le_sum_of_subset_of_nonneg (multiIndicesUpTo3_mono hle)
    fun α _ _ => gridSupNorm_nonneg (gridIterFwdDiff h α u)

lemma gridL2Norm_iterFwdDiff_le {N : ℕ} [NeZero N] (h : ℝ) {k : ℕ} {α : List (Fin 3)}
    (hα : α.length ≤ k) (u : Grid3 N → ℝ) :
    gridL2Norm h (gridIterFwdDiff h α u) ≤ gridSobolevNorm h k u :=
  Finset.single_le_sum (f := fun β => gridL2Norm h (gridIterFwdDiff h β u))
    (fun β _ => gridL2Norm_nonneg h (gridIterFwdDiff h β u))
    (mem_multiIndicesUpTo3_iff.mpr hα)

lemma gridSupNorm_iterFwdDiff_le {N : ℕ} [NeZero N] (h : ℝ) {k : ℕ} {α : List (Fin 3)}
    (hα : α.length ≤ k) (u : Grid3 N → ℝ) :
    gridSupNorm (gridIterFwdDiff h α u) ≤ gridDiffSupNorm h k u :=
  Finset.single_le_sum (f := fun β => gridSupNorm (gridIterFwdDiff h β u))
    (fun β _ => gridSupNorm_nonneg (gridIterFwdDiff h β u))
    (mem_multiIndicesUpTo3_iff.mpr hα)

lemma gridIterFwdDiff_append {N : ℕ} (h : ℝ) (α β : List (Fin 3)) (u : Grid3 N → ℝ) :
    gridIterFwdDiff h (α ++ β) u = gridIterFwdDiff h α (gridIterFwdDiff h β u) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
      dsimp only [List.cons_append, gridIterFwdDiff]
      rw [ih]

lemma gridFwdDiff_iterFwdDiff_comm {N : ℕ} (h : ℝ) (i : Fin 3) (α : List (Fin 3))
    (u : Grid3 N → ℝ) :
    gridFwdDiff h i (gridIterFwdDiff h α u) = gridIterFwdDiff h α (gridFwdDiff h i u) := by
  induction α with
  | nil => rfl
  | cons j α ih =>
      dsimp only [gridIterFwdDiff]
      rw [← ih, gridFwdDiff_comm]

lemma gridIterFwdDiff_shiftPos_comm {N : ℕ} (h : ℝ) (i : Fin 3) (α : List (Fin 3))
    (u : Grid3 N → ℝ) :
    gridIterFwdDiff h α (gridShiftPos i u) = gridShiftPos i (gridIterFwdDiff h α u) := by
  induction α with
  | nil => rfl
  | cons j α ih =>
      dsimp only [gridIterFwdDiff]
      rw [ih]
      funext m
      dsimp only [gridFwdDiff, gridShiftPos]
      have hcomm : m + gridBasis3 N j + gridBasis3 N i =
          m + gridBasis3 N i + gridBasis3 N j := by abel
      rw [hcomm]

lemma gridIterFwdDiff_add {N : ℕ} (h : ℝ) (α : List (Fin 3)) (u v : Grid3 N → ℝ) :
    gridIterFwdDiff h α (fun m => u m + v m) =
      fun m => gridIterFwdDiff h α u m + gridIterFwdDiff h α v m := by
  induction α with
  | nil => rfl
  | cons i α ih =>
      dsimp only [gridIterFwdDiff]
      rw [ih]
      funext m
      dsimp only [gridFwdDiff]; ring

lemma gridIterFwdDiff_sub {N : ℕ} (h : ℝ) (α : List (Fin 3)) (u v : Grid3 N → ℝ) :
    gridIterFwdDiff h α (fun m => u m - v m) =
      fun m => gridIterFwdDiff h α u m - gridIterFwdDiff h α v m := by
  induction α with
  | nil => rfl
  | cons i α ih =>
      dsimp only [gridIterFwdDiff]
      rw [ih]
      funext m
      dsimp only [gridFwdDiff]; ring

lemma gridIterFwdDiff_neg {N : ℕ} (h : ℝ) (α : List (Fin 3)) (u : Grid3 N → ℝ) :
    gridIterFwdDiff h α (fun m => - u m) = fun m => - gridIterFwdDiff h α u m := by
  induction α with
  | nil => rfl
  | cons i α ih =>
      dsimp only [gridIterFwdDiff]
      rw [ih]
      funext m
      dsimp only [gridFwdDiff]; ring

lemma gridIterFwdDiff_const_mul {N : ℕ} (h : ℝ) (α : List (Fin 3)) (c : ℝ) (u : Grid3 N → ℝ) :
    gridIterFwdDiff h α (fun m => c * u m) = fun m => c * gridIterFwdDiff h α u m := by
  induction α with
  | nil => rfl
  | cons i α ih =>
      dsimp only [gridIterFwdDiff]
      rw [ih]
      funext m
      dsimp only [gridFwdDiff]; ring

lemma gridIterFwdDiff_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (α : List (Fin 3)) (f : ι → Grid3 N → ℝ) :
    gridIterFwdDiff h α (fun m => ∑ a ∈ s, f a m) =
      fun m => ∑ a ∈ s, gridIterFwdDiff h α (f a) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      induction α with
      | nil => rfl
      | cons i α ih =>
          dsimp only [gridIterFwdDiff]
          rw [ih]
          funext m; simp [gridFwdDiff]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [gridIterFwdDiff_add, ih]

lemma gridSobolevNorm_shiftPos {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (i : Fin 3)
    (u : Grid3 N → ℝ) :
    gridSobolevNorm h k (gridShiftPos i u) = gridSobolevNorm h k u := by
  dsimp only [gridSobolevNorm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [gridIterFwdDiff_shiftPos_comm, gridL2Norm_shiftPos]

lemma gridDiffSupNorm_shiftPos_le {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (i : Fin 3)
    (u : Grid3 N → ℝ) :
    gridDiffSupNorm h k (gridShiftPos i u) ≤ gridDiffSupNorm h k u := by
  dsimp only [gridDiffSupNorm]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [gridIterFwdDiff_shiftPos_comm]
  exact gridSupNorm_shiftPos_le i _

lemma gridSobolevNorm_fwdDiff_le {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (i : Fin 3)
    (u : Grid3 N → ℝ) :
    gridSobolevNorm h k (gridFwdDiff h i u) ≤ gridSobolevNorm h (k + 1) u := by
  dsimp only [gridSobolevNorm]
  have heq :
      ∑ α ∈ multiIndicesUpTo3 k, gridL2Norm h (gridIterFwdDiff h α (gridFwdDiff h i u)) =
        ∑ β ∈ (multiIndicesUpTo3 k).image (fun α => i :: α),
          gridL2Norm h (gridIterFwdDiff h β u) := by
    rw [Finset.sum_image fun α₁ _ α₂ _ hcons => (List.cons.inj hcons).2]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← gridFwdDiff_iterFwdDiff_comm]
    rfl
  rw [heq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun β _ _ => gridL2Norm_nonneg h (gridIterFwdDiff h β u))
  intro β hβ
  rcases Finset.mem_image.mp hβ with ⟨α, hα, rfl⟩
  exact mem_multiIndicesUpTo3_iff.mpr
    (Nat.succ_le_succ (mem_multiIndicesUpTo3_iff.mp hα))

lemma gridDiffSupNorm_fwdDiff_le {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (i : Fin 3)
    (u : Grid3 N → ℝ) :
    gridDiffSupNorm h k (gridFwdDiff h i u) ≤ gridDiffSupNorm h (k + 1) u := by
  dsimp only [gridDiffSupNorm]
  have heq :
      ∑ α ∈ multiIndicesUpTo3 k, gridSupNorm (gridIterFwdDiff h α (gridFwdDiff h i u)) =
        ∑ β ∈ (multiIndicesUpTo3 k).image (fun α => i :: α),
          gridSupNorm (gridIterFwdDiff h β u) := by
    rw [Finset.sum_image fun α₁ _ α₂ _ hcons => (List.cons.inj hcons).2]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← gridFwdDiff_iterFwdDiff_comm]
    rfl
  rw [heq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun β _ _ => gridSupNorm_nonneg (gridIterFwdDiff h β u))
  intro β hβ
  rcases Finset.mem_image.mp hβ with ⟨α, hα, rfl⟩
  exact mem_multiIndicesUpTo3_iff.mpr
    (Nat.succ_le_succ (mem_multiIndicesUpTo3_iff.mp hα))

lemma gridSobolevNorm_cenDiff_le {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (i : Fin 3)
    (u : Grid3 N → ℝ) :
    gridSobolevNorm h k (gridCenDiff h i u) ≤ gridSobolevNorm h (k + 1) u := by
  refine le_trans ?_ (gridSobolevNorm_fwdDiff_le h k i u)
  dsimp only [gridSobolevNorm]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [gridIterFwdDiff_cenDiff_comm, ← gridFwdDiff_iterFwdDiff_comm]
  exact (gridCenDiff_l2_and_sup_le hh i (gridIterFwdDiff h α u)).1

lemma gridDiffSupNorm_cenDiff_le {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (i : Fin 3)
    (u : Grid3 N → ℝ) :
    gridDiffSupNorm h k (gridCenDiff h i u) ≤ gridDiffSupNorm h (k + 1) u := by
  refine le_trans ?_ (gridDiffSupNorm_fwdDiff_le h k i u)
  dsimp only [gridDiffSupNorm]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [gridIterFwdDiff_cenDiff_comm, ← gridFwdDiff_iterFwdDiff_comm]
  exact (gridCenDiff_l2_and_sup_le hh i (gridIterFwdDiff h α u)).2

/-- Higher-order discrete `3D` Sobolev embedding:
`‖u‖_{W^{r, ∞}_h} ≤ C_{Sob, r}(P_box) * ‖u‖_{H^{r + 3}_h}` independently of mesh size `N`. -/
lemma gridDiffSupNorm_le_sobolev3 {N : ℕ} [NeZero N] {P_box : ℝ} (hP : 0 < P_box)
    (r : ℕ) (u : Grid3 N → ℝ) :
    let L : ℝ := 2 * P_box
    let h : ℝ := L / (N : ℝ)
    let C_sob_r : ℝ :=
      8 * ((multiIndicesUpTo3 r).card : ℝ) * (L ^ ((3 : ℝ) / 2) * (1 + L⁻¹) ^ 3)
    gridDiffSupNorm h r u ≤ C_sob_r * gridSobolevNorm h (r + 3) u := by
  intro L h C_sob_r
  have hL : 0 < L := by dsimp only [L]; positivity
  let C0 : ℝ := L ^ ((3 : ℝ) / 2) * (1 + L⁻¹) ^ 3
  have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hcard_cube : (cubeMultiIndices3.card : ℝ) ≤ 8 := by
    have hc : cubeMultiIndices3.card ≤ 8 := by decide
    exact_mod_cast hc
  have hEach : ∀ α ∈ multiIndicesUpTo3 r,
      gridSupNorm (gridIterFwdDiff h α u) ≤ 8 * C0 * gridSobolevNorm h (r + 3) u := by
    intro α hα
    have hlen_α : α.length ≤ r := mem_multiIndicesUpTo3_iff.mp hα
    have hsob := gridSupNorm_le_sobolev3 hP (gridIterFwdDiff h α u)
    dsimp only at hsob
    have hsum_le :
        ∑ σ ∈ cubeMultiIndices3,
          gridL2Norm h (gridIterFwdDiff h σ (gridIterFwdDiff h α u)) ≤
        8 * gridSobolevNorm h (r + 3) u := by
      calc ∑ σ ∈ cubeMultiIndices3,
              gridL2Norm h (gridIterFwdDiff h σ (gridIterFwdDiff h α u))
          ≤ ∑ _σ ∈ cubeMultiIndices3, gridSobolevNorm h (r + 3) u := by
            refine Finset.sum_le_sum fun σ hσ => ?_
            rw [← gridIterFwdDiff_append]
            refine gridL2Norm_iterFwdDiff_le h ?_ u
            rw [List.length_append]
            have hσ3 := length_le_three_of_mem_cubeMultiIndices3 hσ
            omega
        _ = (cubeMultiIndices3.card : ℝ) * gridSobolevNorm h (r + 3) u := by
            simp [nsmul_eq_mul]
        _ ≤ 8 * gridSobolevNorm h (r + 3) u :=
            mul_le_mul_of_nonneg_right hcard_cube (gridSobolevNorm_nonneg h (r + 3) u)
    calc gridSupNorm (gridIterFwdDiff h α u)
        ≤ C0 * ∑ σ ∈ cubeMultiIndices3,
            gridL2Norm h (gridIterFwdDiff h σ (gridIterFwdDiff h α u)) := hsob
      _ ≤ C0 * (8 * gridSobolevNorm h (r + 3) u) :=
          mul_le_mul_of_nonneg_left hsum_le hC0_nn
      _ = 8 * C0 * gridSobolevNorm h (r + 3) u := by ring
  dsimp only [gridDiffSupNorm]
  calc ∑ α ∈ multiIndicesUpTo3 r, gridSupNorm (gridIterFwdDiff h α u)
      ≤ ∑ _α ∈ multiIndicesUpTo3 r, (8 * C0 * gridSobolevNorm h (r + 3) u) :=
        Finset.sum_le_sum hEach
    _ = C_sob_r * gridSobolevNorm h (r + 3) u := by
        simp only [Finset.sum_const, nsmul_eq_mul, C_sob_r, C0]
        ring

/-! #### 4B. Universal Tame Product, Advection Commutator, and Matrix-Inverse Bounds -/

/-- Submultiplicative `W^{k, ∞}_h` product estimate:
`‖f * g‖_{W^{k, ∞}_h} ≤ ((multiIndicesUpTo3 k).card * 2 ^ k) * ‖f‖_{W^{k, ∞}_h} * ‖g‖_{W^{k, ∞}_h}`. -/
lemma gridDiffSupNorm_mul_le {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (k : ℕ) (f g : Grid3 N → ℝ) :
    gridDiffSupNorm h k (fun m => f m * g m) ≤
      ((multiIndicesUpTo3 k).card : ℝ) * (2 : ℝ) ^ k *
        gridDiffSupNorm h k f * gridDiffSupNorm h k g := by
  have hsingle : ∀ (α : List (Fin 3)) (F G : Grid3 N → ℝ),
      gridSupNorm (gridIterFwdDiff h α (fun m => F m * G m)) ≤
        (2 : ℝ) ^ α.length *
          gridDiffSupNorm h α.length F * gridDiffSupNorm h α.length G := by
    intro α
    induction α with
    | nil =>
        intro F G
        have h0F : gridSupNorm F ≤ gridDiffSupNorm h 0 F :=
          gridSupNorm_iterFwdDiff_le h (α := []) le_rfl F
        have h0G : gridSupNorm G ≤ gridDiffSupNorm h 0 G :=
          gridSupNorm_iterFwdDiff_le h (α := []) le_rfl G
        have hprod : gridSupNorm (fun m => F m * G m) ≤ gridSupNorm F * gridSupNorm G :=
          gridSupNorm_le_iff.mpr fun m => by
            rw [abs_mul]
            exact mul_le_mul (abs_le_gridSupNorm F m) (abs_le_gridSupNorm G m)
              (abs_nonneg _) (gridSupNorm_nonneg F)
        calc gridSupNorm (gridIterFwdDiff h [] (fun m => F m * G m))
            ≤ gridSupNorm F * gridSupNorm G := hprod
          _ ≤ gridDiffSupNorm h 0 F * gridDiffSupNorm h 0 G :=
              mul_le_mul h0F h0G (gridSupNorm_nonneg G) (gridDiffSupNorm_nonneg h 0 F)
          _ = (2 : ℝ) ^ ([] : List (Fin 3)).length *
                gridDiffSupNorm h ([] : List (Fin 3)).length F *
                gridDiffSupNorm h ([] : List (Fin 3)).length G := by simp
    | cons i α ih =>
        intro F G
        have hdecomp :
            gridIterFwdDiff h (i :: α) (fun m => F m * G m) =
              fun m =>
                gridIterFwdDiff h α (fun n => F n * gridFwdDiff h i G n) m +
                gridIterFwdDiff h α (fun n => gridFwdDiff h i F n * gridShiftPos i G n) m := by
          change gridFwdDiff h i (gridIterFwdDiff h α (fun m => F m * G m)) = _
          rw [gridFwdDiff_iterFwdDiff_comm]
          have hfn : gridFwdDiff h i (fun m => F m * G m) =
              fun n => F n * gridFwdDiff h i G n + gridFwdDiff h i F n * gridShiftPos i G n :=
            funext (gridFwdDiff_mul hh i F G)
          rw [hfn, gridIterFwdDiff_add]
        have htri_sup :
            gridSupNorm (gridIterFwdDiff h (i :: α) (fun m => F m * G m)) ≤
              gridSupNorm (gridIterFwdDiff h α (fun n => F n * gridFwdDiff h i G n)) +
              gridSupNorm (gridIterFwdDiff h α
                (fun n => gridFwdDiff h i F n * gridShiftPos i G n)) := by
          rw [hdecomp]
          refine gridSupNorm_le_iff.mpr fun m => ?_
          exact le_trans (abs_add_le _ _)
            (add_le_add (abs_le_gridSupNorm _ m) (abs_le_gridSupNorm _ m))
        have h1 := le_trans (ih F (gridFwdDiff h i G)) (by
          have ha : gridDiffSupNorm h α.length F ≤ gridDiffSupNorm h (α.length + 1) F :=
            gridDiffSupNorm_mono h (Nat.le_succ _) F
          have hb : gridDiffSupNorm h α.length (gridFwdDiff h i G) ≤
              gridDiffSupNorm h (α.length + 1) G := gridDiffSupNorm_fwdDiff_le h α.length i G
          have hc : 0 ≤ (2 : ℝ) ^ α.length := by positivity
          calc (2 : ℝ) ^ α.length * gridDiffSupNorm h α.length F *
                gridDiffSupNorm h α.length (gridFwdDiff h i G)
              = (2 : ℝ) ^ α.length *
                  (gridDiffSupNorm h α.length F *
                    gridDiffSupNorm h α.length (gridFwdDiff h i G)) := by ring
            _ ≤ (2 : ℝ) ^ α.length *
                  (gridDiffSupNorm h (α.length + 1) F *
                    gridDiffSupNorm h (α.length + 1) G) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul ha hb (gridDiffSupNorm_nonneg _ _ _)
                    (gridDiffSupNorm_nonneg _ _ _)) hc
            _ = (2 : ℝ) ^ α.length * gridDiffSupNorm h (α.length + 1) F *
                  gridDiffSupNorm h (α.length + 1) G := by ring)
        have h2 := le_trans (ih (gridFwdDiff h i F) (gridShiftPos i G)) (by
          have ha : gridDiffSupNorm h α.length (gridFwdDiff h i F) ≤
              gridDiffSupNorm h (α.length + 1) F := gridDiffSupNorm_fwdDiff_le h α.length i F
          have hb : gridDiffSupNorm h α.length (gridShiftPos i G) ≤
              gridDiffSupNorm h (α.length + 1) G :=
            le_trans (gridDiffSupNorm_shiftPos_le h α.length i G)
              (gridDiffSupNorm_mono h (Nat.le_succ _) G)
          have hc : 0 ≤ (2 : ℝ) ^ α.length := by positivity
          calc (2 : ℝ) ^ α.length * gridDiffSupNorm h α.length (gridFwdDiff h i F) *
                gridDiffSupNorm h α.length (gridShiftPos i G)
              = (2 : ℝ) ^ α.length *
                  (gridDiffSupNorm h α.length (gridFwdDiff h i F) *
                    gridDiffSupNorm h α.length (gridShiftPos i G)) := by ring
            _ ≤ (2 : ℝ) ^ α.length *
                  (gridDiffSupNorm h (α.length + 1) F *
                    gridDiffSupNorm h (α.length + 1) G) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul ha hb (gridDiffSupNorm_nonneg _ _ _)
                    (gridDiffSupNorm_nonneg _ _ _)) hc
            _ = (2 : ℝ) ^ α.length * gridDiffSupNorm h (α.length + 1) F *
                  gridDiffSupNorm h (α.length + 1) G := by ring)
        dsimp only [List.length_cons]
        rw [pow_succ]
        linarith [htri_sup, h1, h2]
  dsimp only [gridDiffSupNorm]
  calc ∑ α ∈ multiIndicesUpTo3 k,
          gridSupNorm (gridIterFwdDiff h α (fun m => f m * g m))
      ≤ ∑ _α ∈ multiIndicesUpTo3 k,
          ((2 : ℝ) ^ k * gridDiffSupNorm h k f * gridDiffSupNorm h k g) := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hlen : α.length ≤ k := mem_multiIndicesUpTo3_iff.mp hα
        have hpow : (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) hlen
        have ha := gridDiffSupNorm_mono h hlen f
        have hb := gridDiffSupNorm_mono h hlen g
        calc gridSupNorm (gridIterFwdDiff h α (fun m => f m * g m))
            ≤ (2 : ℝ) ^ α.length *
                (gridDiffSupNorm h α.length f * gridDiffSupNorm h α.length g) := by
              linarith [hsingle α f g]
          _ ≤ (2 : ℝ) ^ k * (gridDiffSupNorm h k f * gridDiffSupNorm h k g) :=
              mul_le_mul hpow
                (mul_le_mul ha hb (gridDiffSupNorm_nonneg h _ g) (gridDiffSupNorm_nonneg h k f))
                (mul_nonneg (gridDiffSupNorm_nonneg h _ f) (gridDiffSupNorm_nonneg h _ g))
                (by positivity)
          _ = (2 : ℝ) ^ k * gridDiffSupNorm h k f * gridDiffSupNorm h k g := by ring
    _ = ((multiIndicesUpTo3 k).card : ℝ) * (2 : ℝ) ^ k *
          gridDiffSupNorm h k f * gridDiffSupNorm h k g := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Balanced min-pairing `min (‖f‖_{W^{r, ∞}_h} * ‖g‖_{H^s_h}) (‖f‖_{H^r_h} * ‖g‖_{W^{s, ∞}_h})`
driving both the tame product and advection-commutator inductions. -/
def gridTamePair {N : ℕ} [NeZero N] (h : ℝ) (f g : Grid3 N → ℝ) (r s : ℕ) : ℝ :=
  min (gridDiffSupNorm h r f * gridSobolevNorm h s g)
      (gridSobolevNorm h r f * gridDiffSupNorm h s g)

lemma gridTamePair_nonneg {N : ℕ} [NeZero N] (h : ℝ) (f g : Grid3 N → ℝ) (r s : ℕ) :
    0 ≤ gridTamePair h f g r s :=
  le_min (mul_nonneg (gridDiffSupNorm_nonneg h r f) (gridSobolevNorm_nonneg h s g))
    (mul_nonneg (gridSobolevNorm_nonneg h r f) (gridDiffSupNorm_nonneg h s g))

lemma gridTamePair_mono {N : ℕ} [NeZero N] (h : ℝ) (f g : Grid3 N → ℝ)
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    gridTamePair h f g r₁ s₁ ≤ gridTamePair h f g r₂ s₂ := by
  dsimp only [gridTamePair]
  refine le_min ?_ ?_
  · exact le_trans (min_le_left _ _)
      (mul_le_mul (gridDiffSupNorm_mono h hr f) (gridSobolevNorm_mono h hs g)
        (gridSobolevNorm_nonneg h s₁ g) (gridDiffSupNorm_nonneg h r₂ f))
  · exact le_trans (min_le_right _ _)
      (mul_le_mul (gridSobolevNorm_mono h hr f) (gridDiffSupNorm_mono h hs g)
        (gridDiffSupNorm_nonneg h s₁ g) (gridSobolevNorm_nonneg h r₂ f))

lemma gridTamePair_fwdDiff_right {N : ℕ} [NeZero N] (h : ℝ) (i : Fin 3)
    (f g : Grid3 N → ℝ) (r s : ℕ) :
    gridTamePair h f (gridFwdDiff h i g) r s ≤ gridTamePair h f g r (s + 1) := by
  dsimp only [gridTamePair]
  refine le_min ?_ ?_
  · exact le_trans (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (gridSobolevNorm_fwdDiff_le h s i g)
        (gridDiffSupNorm_nonneg h r f))
  · exact le_trans (min_le_right _ _)
      (mul_le_mul_of_nonneg_left (gridDiffSupNorm_fwdDiff_le h s i g)
        (gridSobolevNorm_nonneg h r f))

lemma gridTamePair_fwdDiff_left_shift {N : ℕ} [NeZero N] (h : ℝ) (i : Fin 3)
    (f g : Grid3 N → ℝ) (r s : ℕ) :
    gridTamePair h (gridFwdDiff h i f) (gridShiftPos i g) r s ≤
      gridTamePair h f g (r + 1) s := by
  dsimp only [gridTamePair]
  refine le_min ?_ ?_
  · refine le_trans (min_le_left _ _) ?_
    rw [gridSobolevNorm_shiftPos]
    exact mul_le_mul_of_nonneg_right (gridDiffSupNorm_fwdDiff_le h r i f)
      (gridSobolevNorm_nonneg h s g)
  · exact le_trans (min_le_right _ _)
      (mul_le_mul (gridSobolevNorm_fwdDiff_le h r i f)
        (gridDiffSupNorm_shiftPos_le h s i g)
        (gridDiffSupNorm_nonneg h s _) (gridSobolevNorm_nonneg h (r + 1) f))

/-- Core single-multi-index tame `L²_h` product estimate:
`‖Δ^α (f * g)‖_{L²_h} ≤ 2^{|α|} ∑_{r=0}^{|α|} gridTamePair h f g r (|α| - r)`. -/
lemma gridIterFwdDiff_mul_l2_le_tameSum {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    (α : List (Fin 3)) (f g : Grid3 N → ℝ) :
    gridL2Norm h (gridIterFwdDiff h α (fun m => f m * g m)) ≤
      (2 : ℝ) ^ α.length *
        ∑ r ∈ Finset.range (α.length + 1), gridTamePair h f g r (α.length - r) := by
  induction α generalizing f g with
  | nil =>
      simp only [List.length_nil, pow_zero, Nat.zero_add, Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, one_mul, gridIterFwdDiff, gridTamePair]
      refine le_min ?_ ?_
      · have h1 := gridL2Norm_pointwise_mul_le hh.le f g
        have hF : gridSupNorm f ≤ gridDiffSupNorm h 0 f :=
          gridSupNorm_iterFwdDiff_le h (α := []) le_rfl f
        have hG : gridL2Norm h g ≤ gridSobolevNorm h 0 g :=
          gridL2Norm_iterFwdDiff_le h (α := []) le_rfl g
        exact le_trans h1 (mul_le_mul hF hG (gridL2Norm_nonneg h g)
          (gridDiffSupNorm_nonneg h 0 f))
      · have hcomm : (fun m => f m * g m) = fun m => g m * f m := funext fun m => mul_comm _ _
        rw [hcomm]
        have h1 := gridL2Norm_pointwise_mul_le hh.le g f
        have hG : gridSupNorm g ≤ gridDiffSupNorm h 0 g :=
          gridSupNorm_iterFwdDiff_le h (α := []) le_rfl g
        have hF : gridL2Norm h f ≤ gridSobolevNorm h 0 f :=
          gridL2Norm_iterFwdDiff_le h (α := []) le_rfl f
        calc gridL2Norm h (fun m => g m * f m)
            ≤ gridSupNorm g * gridL2Norm h f := h1
          _ ≤ gridDiffSupNorm h 0 g * gridSobolevNorm h 0 f :=
              mul_le_mul hG hF (gridL2Norm_nonneg h f) (gridDiffSupNorm_nonneg h 0 g)
          _ = gridSobolevNorm h 0 f * gridDiffSupNorm h 0 g := mul_comm _ _
  | cons i α ih =>
      let n : ℕ := α.length
      have hdecomp :
          gridIterFwdDiff h (i :: α) (fun m => f m * g m) =
            fun m =>
              gridIterFwdDiff h α (fun p => f p * gridFwdDiff h i g p) m +
              gridIterFwdDiff h α (fun p => gridFwdDiff h i f p * gridShiftPos i g p) m := by
        change gridFwdDiff h i (gridIterFwdDiff h α (fun m => f m * g m)) = _
        rw [gridFwdDiff_iterFwdDiff_comm]
        have hfn : gridFwdDiff h i (fun m => f m * g m) =
            fun p => f p * gridFwdDiff h i g p + gridFwdDiff h i f p * gridShiftPos i g p :=
          funext (gridFwdDiff_mul hh.ne' i f g)
        rw [hfn, gridIterFwdDiff_add]
      have htri := by
        have h := gridL2Norm_add_le hh.le
          (gridIterFwdDiff h α (fun p => f p * gridFwdDiff h i g p))
          (gridIterFwdDiff h α (fun p => gridFwdDiff h i f p * gridShiftPos i g p))
        rwa [← hdecomp] at h
      have hsum1 :
          ∑ r ∈ Finset.range (n + 1), gridTamePair h f (gridFwdDiff h i g) r (n - r) ≤
            ∑ r ∈ Finset.range (n + 2), gridTamePair h f g r (n + 1 - r) := by
        rw [Finset.sum_range_succ _ (n + 1)]
        have hlast_nn : 0 ≤ gridTamePair h f g (n + 1) (n + 1 - (n + 1)) :=
          gridTamePair_nonneg h f g _ _
        have hle_sub :
            ∑ r ∈ Finset.range (n + 1), gridTamePair h f (gridFwdDiff h i g) r (n - r) ≤
              ∑ r ∈ Finset.range (n + 1), gridTamePair h f g r (n + 1 - r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub_eq : n - r + 1 = n + 1 - r := by omega
          rw [← hsub_eq]
          exact gridTamePair_fwdDiff_right h i f g r (n - r)
        linarith
      have hsum2 :
          ∑ r ∈ Finset.range (n + 1),
            gridTamePair h (gridFwdDiff h i f) (gridShiftPos i g) r (n - r) ≤
          ∑ r ∈ Finset.range (n + 2), gridTamePair h f g r (n + 1 - r) := by
        rw [Finset.sum_range_succ' _ (n + 1)]
        have h0_nn : 0 ≤ gridTamePair h f g 0 (n + 1 - 0) := gridTamePair_nonneg h f g _ _
        have hle_sub :
            ∑ r ∈ Finset.range (n + 1),
              gridTamePair h (gridFwdDiff h i f) (gridShiftPos i g) r (n - r) ≤
            ∑ r ∈ Finset.range (n + 1),
              gridTamePair h f g (r + 1) (n + 1 - (r + 1)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          simp only [Nat.add_sub_add_right]
          exact gridTamePair_fwdDiff_left_shift h i f g r (n - r)
        linarith
      have h1 := le_trans (ih f (gridFwdDiff h i g))
        (mul_le_mul_of_nonneg_left hsum1 (by positivity))
      have h2 := le_trans (ih (gridFwdDiff h i f) (gridShiftPos i g))
        (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      dsimp only [List.length_cons]
      change gridL2Norm h (gridIterFwdDiff h (i :: α) (fun m => f m * g m)) ≤
        (2 : ℝ) ^ (n + 1) * ∑ r ∈ Finset.range (n + 2), gridTamePair h f g r (n + 1 - r)
      rw [pow_succ]
      linarith [htri, h1, h2]

/-- **Universal Tame `H^k_h` Bilinear Product Estimate (`gridSobolevNorm_mul_tame`)**:
For every `k : ℕ` and `f, g : Grid3 N → ℝ` (`h > 0`),
`‖f * g‖_{H^k_h} ≤ C_k * (‖f‖_{W^{⌊k/2⌋, ∞}_h} * ‖g‖_{H^k_h} + ‖f‖_{H^k_h} * ‖g‖_{W^{⌊k/2⌋, ∞}_h})`
with explicit mesh-independent constant `C_k = (multiIndicesUpTo3 k).card * (k + 1) * 2 ^ k`. -/
theorem gridSobolevNorm_mul_tame {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    (k : ℕ) (f g : Grid3 N → ℝ) :
    let C_tame : ℝ := ((multiIndicesUpTo3 k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k
    gridSobolevNorm h k (fun m => f m * g m) ≤
      C_tame *
        (gridDiffSupNorm h (k / 2) f * gridSobolevNorm h k g +
         gridSobolevNorm h k f * gridDiffSupNorm h (k / 2) g) := by
  intro C_tame
  let B_fg : ℝ :=
    gridDiffSupNorm h (k / 2) f * gridSobolevNorm h k g +
    gridSobolevNorm h k f * gridDiffSupNorm h (k / 2) g
  have hB_nn : 0 ≤ B_fg :=
    add_nonneg (mul_nonneg (gridDiffSupNorm_nonneg _ _ _) (gridSobolevNorm_nonneg _ _ _))
      (mul_nonneg (gridSobolevNorm_nonneg _ _ _) (gridDiffSupNorm_nonneg _ _ _))
  have hpair_le : ∀ {n r : ℕ}, n ≤ k → r ≤ n →
      gridTamePair h f g r (n - r) ≤ B_fg := by
    intro n r hn hr
    by_cases hr_half : r ≤ k / 2
    · have h1 : gridTamePair h f g r (n - r) ≤
          gridDiffSupNorm h (k / 2) f * gridSobolevNorm h k g :=
        le_trans (gridTamePair_mono h f g hr_half (by omega : n - r ≤ k)) (min_le_left _ _)
      have hnn : 0 ≤ gridSobolevNorm h k f * gridDiffSupNorm h (k / 2) g :=
        mul_nonneg (gridSobolevNorm_nonneg _ _ _) (gridDiffSupNorm_nonneg _ _ _)
      dsimp only [B_fg]; linarith
    · have hnr_half : n - r ≤ k / 2 := by omega
      have h1 : gridTamePair h f g r (n - r) ≤
          gridSobolevNorm h k f * gridDiffSupNorm h (k / 2) g :=
        le_trans (gridTamePair_mono h f g (le_trans hr hn) hnr_half) (min_le_right _ _)
      have hnn : 0 ≤ gridDiffSupNorm h (k / 2) f * gridSobolevNorm h k g :=
        mul_nonneg (gridDiffSupNorm_nonneg _ _ _) (gridSobolevNorm_nonneg _ _ _)
      dsimp only [B_fg]; linarith
  dsimp only [gridSobolevNorm]
  calc ∑ α ∈ multiIndicesUpTo3 k,
          gridL2Norm h (gridIterFwdDiff h α (fun m => f m * g m))
      ≤ ∑ _α ∈ multiIndicesUpTo3 k, (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * B_fg) := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hlen : α.length ≤ k := mem_multiIndicesUpTo3_iff.mp hα
        have h1 := gridIterFwdDiff_mul_l2_le_tameSum hh α f g
        have hsum_le :
            ∑ r ∈ Finset.range (α.length + 1), gridTamePair h f g r (α.length - r) ≤
              ((k + 1 : ℕ) : ℝ) * B_fg := by
          calc ∑ r ∈ Finset.range (α.length + 1), gridTamePair h f g r (α.length - r)
              ≤ ∑ _r ∈ Finset.range (α.length + 1), B_fg :=
                Finset.sum_le_sum fun r hr =>
                  hpair_le hlen (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
            _ = ((α.length + 1 : ℕ) : ℝ) * B_fg := by simp [nsmul_eq_mul]
            _ ≤ ((k + 1 : ℕ) : ℝ) * B_fg :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hlen) hB_nn
        have hpow : (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) hlen
        calc gridL2Norm h (gridIterFwdDiff h α (fun m => f m * g m))
            ≤ (2 : ℝ) ^ α.length * (((k + 1 : ℕ) : ℝ) * B_fg) :=
              le_trans h1 (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          _ ≤ (2 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * B_fg) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * B_fg := by ring
    _ = C_tame * B_fg := by
        simp only [Finset.sum_const, nsmul_eq_mul, C_tame]
        ring

/-- **Universal Tame Advection-Commutator Estimate (`gridCommutator_cenDiff_tame`)**:
For every `k : ℕ`, every multi-index `α : List (Fin 3)` with `α.length ≤ k`, every `i : Fin 3`,
and every `f, u : Grid3 N → ℝ` (`h > 0`), the commutator
`[Δ^α, f] (D_i u) = Δ^α (f * D_i u) - f * D_i (Δ^α u)` satisfies
`‖Δ^α (f * D_i u) - f * D_i (Δ^α u)‖_{L²_h} ≤ ((k + 1) * 2 ^ k) *
  (‖f‖_{W^{⌊(k+1)/2⌋, ∞}_h} * ‖u‖_{H^k_h} + ‖f‖_{H^k_h} * ‖u‖_{W^{⌊(k+1)/2⌋, ∞}_h})`. -/
theorem gridCommutator_cenDiff_tame {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    {k : ℕ} {α : List (Fin 3)} (hα : α.length ≤ k) (i : Fin 3)
    (f u : Grid3 N → ℝ) :
    gridL2Norm h
      (fun m =>
        gridIterFwdDiff h α (fun n => f n * gridCenDiff h i u n) m -
        f m * gridCenDiff h i (gridIterFwdDiff h α u) m) ≤
      (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) *
        (gridDiffSupNorm h ((k + 1) / 2) f * gridSobolevNorm h k u +
         gridSobolevNorm h k f * gridDiffSupNorm h ((k + 1) / 2) u) := by
  -- Step 1: General commutator bound `‖Δ^β (f * U) - f * Δ^β U‖₂ ≤ 2^{|β|} ∑_{r=0}^{|β|-1} M(f, U, r+1, |β|-1-r)`.
  have hcomm_gen : ∀ (β : List (Fin 3)) (U : Grid3 N → ℝ),
      gridL2Norm h
        (fun m => gridIterFwdDiff h β (fun n => f n * U n) m - f m * gridIterFwdDiff h β U m) ≤
        (2 : ℝ) ^ β.length *
          ∑ r ∈ Finset.range β.length, gridTamePair h f U (r + 1) (β.length - 1 - r) := by
    intro β
    induction β with
    | nil =>
        intro U
        simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, mul_zero,
          gridIterFwdDiff, sub_self]
        dsimp only [gridL2Norm, gridL2Sq]
        simp
    | cons j β ih =>
        intro U
        let n : ℕ := β.length
        -- Identity `[Δ^{j :: β}, f] U = [Δ^β, f] (Δ_j U) + Δ^β ((Δ_j f) * S_j^+ U)`.
        have hid :
            (fun m =>
              gridIterFwdDiff h (j :: β) (fun p => f p * U p) m -
              f m * gridIterFwdDiff h (j :: β) U m) =
            fun m =>
              (gridIterFwdDiff h β (fun p => f p * gridFwdDiff h j U p) m -
               f m * gridIterFwdDiff h β (gridFwdDiff h j U) m) +
              gridIterFwdDiff h β (fun p => gridFwdDiff h j f p * gridShiftPos j U p) m := by
          have h1 : gridIterFwdDiff h (j :: β) (fun p => f p * U p) =
              fun m =>
                gridIterFwdDiff h β (fun p => f p * gridFwdDiff h j U p) m +
                gridIterFwdDiff h β (fun p => gridFwdDiff h j f p * gridShiftPos j U p) m := by
            change gridFwdDiff h j (gridIterFwdDiff h β (fun p => f p * U p)) = _
            rw [gridFwdDiff_iterFwdDiff_comm]
            have hfn : gridFwdDiff h j (fun p => f p * U p) =
                fun p => f p * gridFwdDiff h j U p + gridFwdDiff h j f p * gridShiftPos j U p :=
              funext (gridFwdDiff_mul hh.ne' j f U)
            rw [hfn, gridIterFwdDiff_add]
          have h2 : gridIterFwdDiff h (j :: β) U = gridIterFwdDiff h β (gridFwdDiff h j U) :=
            gridFwdDiff_iterFwdDiff_comm h j β U
          funext m
          rw [h1, h2]
          ring
        rw [hid]
        have htri := gridL2Norm_add_le hh.le
          (fun m => gridIterFwdDiff h β (fun p => f p * gridFwdDiff h j U p) m -
            f m * gridIterFwdDiff h β (gridFwdDiff h j U) m)
          (gridIterFwdDiff h β (fun p => gridFwdDiff h j f p * gridShiftPos j U p))
        have hsum1 :
            ∑ r ∈ Finset.range n,
              gridTamePair h f (gridFwdDiff h j U) (r + 1) (n - 1 - r) ≤
            ∑ r ∈ Finset.range (n + 1), gridTamePair h f U (r + 1) (n - r) := by
          rw [Finset.sum_range_succ]
          have hlast_nn : 0 ≤ gridTamePair h f U (n + 1) (n - n) :=
            gridTamePair_nonneg h f U _ _
          have hle_sub :
              ∑ r ∈ Finset.range n,
                gridTamePair h f (gridFwdDiff h j U) (r + 1) (n - 1 - r) ≤
              ∑ r ∈ Finset.range n, gridTamePair h f U (r + 1) (n - r) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_lt : r < n := Finset.mem_range.mp hr
            have hsub_eq : n - 1 - r + 1 = n - r := by omega
            rw [← hsub_eq]
            exact gridTamePair_fwdDiff_right h j f U (r + 1) (n - 1 - r)
          linarith
        have hsum2 :
            ∑ r ∈ Finset.range (n + 1),
              gridTamePair h (gridFwdDiff h j f) (gridShiftPos j U) r (n - r) ≤
            ∑ r ∈ Finset.range (n + 1), gridTamePair h f U (r + 1) (n - r) :=
          Finset.sum_le_sum fun r _ =>
            gridTamePair_fwdDiff_left_shift h j f U r (n - r)
        have hA := le_trans (ih (gridFwdDiff h j U))
          (mul_le_mul_of_nonneg_left hsum1 (by positivity))
        have hB := le_trans (gridIterFwdDiff_mul_l2_le_tameSum hh β
          (gridFwdDiff h j f) (gridShiftPos j U))
          (mul_le_mul_of_nonneg_left hsum2 (by positivity))
        dsimp only [List.length_cons]
        change _ ≤ (2 : ℝ) ^ (n + 1) *
          ∑ r ∈ Finset.range (n + 1), gridTamePair h f U (r + 1) (n + 1 - 1 - r)
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]
        linarith [htri, hA, hB]
  -- Step 2: Specialize `U = gridCenDiff h i u` and note `D_i (Δ^α u) = Δ^α (D_i u)`.
  have hcomm_D :
      (fun m =>
        gridIterFwdDiff h α (fun n => f n * gridCenDiff h i u n) m -
        f m * gridCenDiff h i (gridIterFwdDiff h α u) m) =
      fun m =>
        gridIterFwdDiff h α (fun n => f n * gridCenDiff h i u n) m -
        f m * gridIterFwdDiff h α (gridCenDiff h i u) m := by
    funext m
    rw [gridIterFwdDiff_cenDiff_comm]
  rw [hcomm_D]
  let B_fu : ℝ :=
    gridDiffSupNorm h ((k + 1) / 2) f * gridSobolevNorm h k u +
    gridSobolevNorm h k f * gridDiffSupNorm h ((k + 1) / 2) u
  have hB_nn : 0 ≤ B_fu :=
    add_nonneg (mul_nonneg (gridDiffSupNorm_nonneg _ _ _) (gridSobolevNorm_nonneg _ _ _))
      (mul_nonneg (gridSobolevNorm_nonneg _ _ _) (gridDiffSupNorm_nonneg _ _ _))
  have hterm_le : ∀ r ∈ Finset.range α.length,
      gridTamePair h f (gridCenDiff h i u) (r + 1) (α.length - 1 - r) ≤ B_fu := by
    intro r hr
    have hr_lt : r < α.length := Finset.mem_range.mp hr
    have hcen_pair :
        gridTamePair h f (gridCenDiff h i u) (r + 1) (α.length - 1 - r) ≤
          gridTamePair h f u (r + 1) (α.length - r) := by
      have hsub_eq : α.length - 1 - r + 1 = α.length - r := by omega
      rw [← hsub_eq]
      dsimp only [gridTamePair]
      refine le_min ?_ ?_
      · exact le_trans (min_le_left _ _)
          (mul_le_mul_of_nonneg_left (gridSobolevNorm_cenDiff_le hh.le _ i u)
            (gridDiffSupNorm_nonneg h (r + 1) f))
      · exact le_trans (min_le_right _ _)
          (mul_le_mul_of_nonneg_left (gridDiffSupNorm_cenDiff_le hh.le _ i u)
            (gridSobolevNorm_nonneg h (r + 1) f))
    refine le_trans hcen_pair ?_
    by_cases hr_half : r + 1 ≤ (k + 1) / 2
    · have h1 : gridTamePair h f u (r + 1) (α.length - r) ≤
          gridDiffSupNorm h ((k + 1) / 2) f * gridSobolevNorm h k u :=
        le_trans (gridTamePair_mono h f u hr_half (by omega : α.length - r ≤ k))
          (min_le_left _ _)
      have hnn : 0 ≤ gridSobolevNorm h k f * gridDiffSupNorm h ((k + 1) / 2) u :=
        mul_nonneg (gridSobolevNorm_nonneg _ _ _) (gridDiffSupNorm_nonneg _ _ _)
      dsimp only [B_fu]; linarith
    · have hnr_half : α.length - r ≤ (k + 1) / 2 := by omega
      have h1 : gridTamePair h f u (r + 1) (α.length - r) ≤
          gridSobolevNorm h k f * gridDiffSupNorm h ((k + 1) / 2) u :=
        le_trans (gridTamePair_mono h f u (by omega : r + 1 ≤ k) hnr_half)
          (min_le_right _ _)
      have hnn : 0 ≤ gridDiffSupNorm h ((k + 1) / 2) f * gridSobolevNorm h k u :=
        mul_nonneg (gridDiffSupNorm_nonneg _ _ _) (gridSobolevNorm_nonneg _ _ _)
      dsimp only [B_fu]; linarith
  have h1 := hcomm_gen α (gridCenDiff h i u)
  have hsum_le :
      ∑ r ∈ Finset.range α.length,
        gridTamePair h f (gridCenDiff h i u) (r + 1) (α.length - 1 - r) ≤
      ((k + 1 : ℕ) : ℝ) * B_fu := by
    calc ∑ r ∈ Finset.range α.length,
            gridTamePair h f (gridCenDiff h i u) (r + 1) (α.length - 1 - r)
        ≤ ∑ _r ∈ Finset.range α.length, B_fu := Finset.sum_le_sum hterm_le
      _ = (α.length : ℝ) * B_fu := by simp [nsmul_eq_mul]
      _ ≤ ((k + 1 : ℕ) : ℝ) * B_fu :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans hα (Nat.le_succ k)) hB_nn
  have hpow : (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hα
  calc gridL2Norm h
          (fun m =>
            gridIterFwdDiff h α (fun n => f n * gridCenDiff h i u n) m -
            f m * gridIterFwdDiff h α (gridCenDiff h i u) m)
      ≤ (2 : ℝ) ^ α.length * (((k + 1 : ℕ) : ℝ) * B_fu) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ ≤ (2 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * B_fu) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) * B_fu := by ring

/-! #### 4C. Tame Discrete Matrix-Inverse Estimates (`W^{r, ∞}_h` and `H^k_h`) -/

lemma gridDiffSupNorm_add_le {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (u v : Grid3 N → ℝ) :
    gridDiffSupNorm h k (fun m => u m + v m) ≤
      gridDiffSupNorm h k u + gridDiffSupNorm h k v := by
  dsimp only [gridDiffSupNorm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [gridIterFwdDiff_add]
  exact gridSupNorm_le_iff.mpr fun m =>
    le_trans (abs_add_le _ _) (add_le_add (abs_le_gridSupNorm _ m) (abs_le_gridSupNorm _ m))

lemma gridDiffSupNorm_neg {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (u : Grid3 N → ℝ) :
    gridDiffSupNorm h k (fun m => - u m) = gridDiffSupNorm h k u := by
  dsimp only [gridDiffSupNorm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [gridIterFwdDiff_neg]
  dsimp only [gridSupNorm]
  congr 1; funext m; exact abs_neg _

lemma gridDiffSupNorm_finset_sum_le {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    (h : ℝ) (k : ℕ) (f : ι → Grid3 N → ℝ) :
    gridDiffSupNorm h k (fun m => ∑ a ∈ s, f a m) ≤
      ∑ a ∈ s, gridDiffSupNorm h k (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      dsimp only [gridDiffSupNorm]
      refine le_of_eq (Finset.sum_eq_zero fun α _ => ?_)
      have h0 : ∀ β : List (Fin 3),
          gridIterFwdDiff h β (fun _ : Grid3 N => (0 : ℝ)) = fun _ => 0 := by
        intro β; induction β with
        | nil => rfl
        | cons i β ih => dsimp only [gridIterFwdDiff]; rw [ih]; funext m; simp [gridFwdDiff]
      rw [h0 α]
      exact le_antisymm (gridSupNorm_le_iff.mpr fun _ => by simp) (gridSupNorm_nonneg _)
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_trans (gridDiffSupNorm_add_le h k (f a) (fun m => ∑ b ∈ s, f b m))
        (add_le_add le_rfl ih)

lemma gridSobolevNorm_add_le {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (u v : Grid3 N → ℝ) :
    gridSobolevNorm h k (fun m => u m + v m) ≤
      gridSobolevNorm h k u + gridSobolevNorm h k v := by
  dsimp only [gridSobolevNorm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [gridIterFwdDiff_add]
  exact gridL2Norm_add_le hh _ _

lemma gridSobolevNorm_neg {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (u : Grid3 N → ℝ) :
    gridSobolevNorm h k (fun m => - u m) = gridSobolevNorm h k u := by
  dsimp only [gridSobolevNorm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [gridIterFwdDiff_neg]
  dsimp only [gridL2Norm, gridL2Sq]
  simp only [neg_sq]

lemma gridSobolevNorm_finset_sum_le {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (f : ι → Grid3 N → ℝ) :
    gridSobolevNorm h k (fun m => ∑ a ∈ s, f a m) ≤
      ∑ a ∈ s, gridSobolevNorm h k (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      dsimp only [gridSobolevNorm]
      refine le_of_eq (Finset.sum_eq_zero fun α _ => ?_)
      have h0 : ∀ β : List (Fin 3),
          gridIterFwdDiff h β (fun _ : Grid3 N => (0 : ℝ)) = fun _ => 0 := by
        intro β; induction β with
        | nil => rfl
        | cons i β ih => dsimp only [gridIterFwdDiff]; rw [ih]; funext m; simp [gridFwdDiff]
      rw [h0 α]
      dsimp only [gridL2Norm, gridL2Sq]; simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_trans (gridSobolevNorm_add_le hh k (f a) (fun m => ∑ b ∈ s, f b m))
        (add_le_add le_rfl ih)

private lemma finset_sum_insert_le_of_nonneg {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ insert a s, g x ≤ g a + ∑ x ∈ s, g x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; linarith [hg a]
  · rw [Finset.sum_insert ha]

private lemma finset_sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s₁ ∪ s₂, g x ≤ ∑ x ∈ s₁, g x + ∑ x ∈ s₂, g x := by
  induction s₁ using Finset.induction_on with
  | empty => simp
  | @insert a s₁ ha ih =>
      rw [Finset.insert_union, Finset.sum_insert ha]
      calc ∑ x ∈ insert a (s₁ ∪ s₂), g x
          ≤ g a + ∑ x ∈ s₁ ∪ s₂, g x := finset_sum_insert_le_of_nonneg a (s₁ ∪ s₂) hg
        _ ≤ g a + (∑ x ∈ s₁, g x + ∑ x ∈ s₂, g x) := add_le_add le_rfl ih
        _ = (g a + ∑ x ∈ s₁, g x) + ∑ x ∈ s₂, g x := by ring

private lemma finset_sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact le_trans (finset_sum_union_le_of_nonneg (t i) (s.biUnion t) hg)
        (add_le_add le_rfl ih)

/-- Order-`(k + 1)` decomposition of `gridDiffSupNorm` and `gridSobolevNorm` into order `0` plus
first forward differences of order `k` (routing through `Δ^β (Δ_i u)` by `Δ_{β ++ [i]} u`!). -/
lemma multiIndicesUpTo3_succ_subset (k : ℕ) :
    multiIndicesUpTo3 (k + 1) ⊆
      insert ([] : List (Fin 3))
        ((Finset.univ : Finset (Fin 3)).biUnion fun i =>
          (multiIndicesUpTo3 k).image (fun β => β ++ [i])) := by
  intro α hα
  have hlen : α.length ≤ k + 1 := mem_multiIndicesUpTo3_iff.mp hα
  rcases List.eq_nil_or_concat α with rfl | ⟨β, i, rfl⟩
  · exact Finset.mem_insert_self [] _
  · rw [List.concat_eq_append] at hlen ⊢
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
    refine Finset.mem_image.mpr ⟨β, mem_multiIndicesUpTo3_iff.mpr ?_, rfl⟩
    simp only [List.length_append, List.length_singleton] at hlen
    omega

lemma gridDiffSupNorm_succ_le {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (u : Grid3 N → ℝ) :
    gridDiffSupNorm h (k + 1) u ≤
      gridSupNorm u + ∑ i : Fin 3, gridDiffSupNorm h k (gridFwdDiff h i u) := by
  dsimp only [gridDiffSupNorm]
  calc ∑ α ∈ multiIndicesUpTo3 (k + 1), gridSupNorm (gridIterFwdDiff h α u)
      ≤ ∑ α ∈ insert ([] : List (Fin 3))
          ((Finset.univ : Finset (Fin 3)).biUnion fun i =>
            (multiIndicesUpTo3 k).image (fun β => β ++ [i])),
          gridSupNorm (gridIterFwdDiff h α u) :=
        Finset.sum_le_sum_of_subset_of_nonneg (multiIndicesUpTo3_succ_subset k)
          fun _ _ _ => gridSupNorm_nonneg _
    _ ≤ gridSupNorm (gridIterFwdDiff h [] u) +
          ∑ α ∈ ((Finset.univ : Finset (Fin 3)).biUnion fun i =>
            (multiIndicesUpTo3 k).image (fun β => β ++ [i])),
            gridSupNorm (gridIterFwdDiff h α u) :=
        finset_sum_insert_le_of_nonneg _ _ (fun _ => gridSupNorm_nonneg _)
    _ ≤ gridSupNorm u +
          ∑ i : Fin 3,
            ∑ α ∈ (multiIndicesUpTo3 k).image (fun β => β ++ [i]),
              gridSupNorm (gridIterFwdDiff h α u) := by
        dsimp only [gridIterFwdDiff]
        exact add_le_add le_rfl
          (finset_sum_biUnion_le_of_nonneg _ _ (fun _ => gridSupNorm_nonneg _))
    _ = gridSupNorm u + ∑ i : Fin 3,
          ∑ β ∈ multiIndicesUpTo3 k,
            gridSupNorm (gridIterFwdDiff h β (gridFwdDiff h i u)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image fun β₁ _ β₂ _ heq => List.append_inj_left' heq rfl]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [gridIterFwdDiff_append]; rfl

lemma gridSobolevNorm_succ_le {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (u : Grid3 N → ℝ) :
    gridSobolevNorm h (k + 1) u ≤
      gridL2Norm h u + ∑ i : Fin 3, gridSobolevNorm h k (gridFwdDiff h i u) := by
  dsimp only [gridSobolevNorm]
  calc ∑ α ∈ multiIndicesUpTo3 (k + 1), gridL2Norm h (gridIterFwdDiff h α u)
      ≤ ∑ α ∈ insert ([] : List (Fin 3))
          ((Finset.univ : Finset (Fin 3)).biUnion fun i =>
            (multiIndicesUpTo3 k).image (fun β => β ++ [i])),
          gridL2Norm h (gridIterFwdDiff h α u) :=
        Finset.sum_le_sum_of_subset_of_nonneg (multiIndicesUpTo3_succ_subset k)
          fun _ _ _ => gridL2Norm_nonneg h _
    _ ≤ gridL2Norm h (gridIterFwdDiff h [] u) +
          ∑ α ∈ ((Finset.univ : Finset (Fin 3)).biUnion fun i =>
            (multiIndicesUpTo3 k).image (fun β => β ++ [i])),
            gridL2Norm h (gridIterFwdDiff h α u) :=
        finset_sum_insert_le_of_nonneg _ _ (fun _ => gridL2Norm_nonneg h _)
    _ ≤ gridL2Norm h u +
          ∑ i : Fin 3,
            ∑ α ∈ (multiIndicesUpTo3 k).image (fun β => β ++ [i]),
              gridL2Norm h (gridIterFwdDiff h α u) := by
        dsimp only [gridIterFwdDiff]
        exact add_le_add le_rfl
          (finset_sum_biUnion_le_of_nonneg _ _ (fun _ => gridL2Norm_nonneg h _))
    _ = gridL2Norm h u + ∑ i : Fin 3,
          ∑ β ∈ multiIndicesUpTo3 k,
            gridL2Norm h (gridIterFwdDiff h β (gridFwdDiff h i u)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image fun β₁ _ β₂ _ heq => List.append_inj_left' heq rfl]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [gridIterFwdDiff_append]; rfl

/-- Explicit recursive `W^{r, ∞}_h` upper bound function for discrete matrix inverses. -/
def invMatrixSupBound (B_inv : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => B_inv
  | r + 1, B_M =>
    let I_prev := invMatrixSupBound B_inv r B_M
    let C_mul := ((multiIndicesUpTo3 r).card : ℝ) * (2 : ℝ) ^ r
    B_inv + 3 * C_mul ^ 2 * I_prev ^ 2 * B_M

lemma invMatrixSupBound_nonneg {B_inv : ℝ} (hB_inv : 0 ≤ B_inv) (r : ℕ)
    {B_M : ℝ} (hB_M : 0 ≤ B_M) :
    0 ≤ invMatrixSupBound B_inv r B_M := by
  induction r with
  | zero => exact hB_inv
  | succ r ih =>
      dsimp only [invMatrixSupBound]
      positivity

private lemma sum_swap_third_to_front {ι : Type} [Fintype ι] (F : Fin 3 → ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ i : Fin 3, F i a b) = ∑ i : Fin 3, ∑ a : ι, ∑ b : ι, F i a b := by
  calc (∑ a : ι, ∑ b : ι, ∑ i : Fin 3, F i a b)
      = ∑ a : ι, ∑ i : Fin 3, ∑ b : ι, F i a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ a : ι, ∑ b : ι, F i a b := Finset.sum_comm

private lemma three_term_linear_bound
    (LHS S1 S2 S3 C_tame C_mul I_sup B_M_sup K_prev A2 : ℝ)
    (hCtame : 0 ≤ C_tame) (hCmul : 0 ≤ C_mul)
    (hsum : LHS ≤ C_tame * C_tame * S1 + C_tame * C_tame * S2 + C_tame * C_mul * S3)
    (h1 : S1 ≤ I_sup * B_M_sup * (K_prev * (1 + A2)))
    (h2 : S2 ≤ I_sup * (1 + A2) * I_sup)
    (h3 : S3 ≤ (K_prev * (1 + A2)) * B_M_sup * I_sup) :
    LHS ≤ C_tame *
      (I_sup * C_tame * (B_M_sup * K_prev + I_sup) +
       K_prev * C_mul * B_M_sup * I_sup) * (1 + A2) := by
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCtame hCtame)
  have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCtame hCtame)
  have h3' := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCtame hCmul)
  have htot :
      C_tame * C_tame * (I_sup * B_M_sup * (K_prev * (1 + A2))) +
      C_tame * C_tame * (I_sup * (1 + A2) * I_sup) +
      C_tame * C_mul * ((K_prev * (1 + A2)) * B_M_sup * I_sup) =
      C_tame *
        (I_sup * C_tame * (B_M_sup * K_prev + I_sup) +
         K_prev * C_mul * B_M_sup * I_sup) * (1 + A2) := by ring
  linarith [hsum, h1', h2', h3', htot]

/-- Reusable 4-index matrix-product sum factorization bound over a `Type 0` finite index set. -/
private lemma four_index_matrix_sum_le {ι : Type} [Fintype ι] (X Y Z : ι → ι → ℝ)
    (hX : ∀ p q, 0 ≤ X p q) (hY : ∀ p q, 0 ≤ Y p q) (hZ : ∀ p q, 0 ≤ Z p q) :
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, X a c * Y c d * Z d b ≤
      (∑ a : ι, ∑ c : ι, X a c) *
      (∑ c : ι, ∑ d : ι, Y c d) *
      (∑ d : ι, ∑ b : ι, Z d b) := by
  have hrew :
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, X a c * Y c d * Z d b) =
      ∑ c : ι, ∑ d : ι, Y c d * (∑ a : ι, X a c) * (∑ b : ι, Z d b) := by
    trans (∑ a : ι, ∑ c : ι, ∑ d : ι, ∑ b : ι, X a c * Y c d * Z d b)
    · refine Finset.sum_congr rfl fun a _ => ?_
      calc ∑ b : ι, ∑ c : ι, ∑ d : ι, X a c * Y c d * Z d b
          = ∑ c : ι, ∑ b : ι, ∑ d : ι, X a c * Y c d * Z d b := Finset.sum_comm
        _ = ∑ c : ι, ∑ d : ι, ∑ b : ι, X a c * Y c d * Z d b :=
            Finset.sum_congr rfl fun c _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hrew]
  calc ∑ c : ι, ∑ d : ι, Y c d * (∑ a : ι, X a c) * (∑ b : ι, Z d b)
      ≤ ∑ c : ι, ∑ d : ι,
          Y c d * (∑ a : ι, ∑ c₁ : ι, X a c₁) * (∑ d₁ : ι, ∑ b : ι, Z d₁ b) := by
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
        have hA : ∑ a : ι, X a c ≤ ∑ a : ι, ∑ c₁ : ι, X a c₁ :=
          Finset.sum_le_sum fun a _ =>
            Finset.single_le_sum (f := fun c₁ => X a c₁)
              (fun c₁ _ => hX a c₁) (Finset.mem_univ c)
        have hB : ∑ b : ι, Z d b ≤ ∑ d₁ : ι, ∑ b : ι, Z d₁ b :=
          Finset.single_le_sum (f := fun d₁ => ∑ b : ι, Z d₁ b)
            (fun d₁ _ => Finset.sum_nonneg fun b _ => hZ d₁ b) (Finset.mem_univ d)
        rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hY c d)
        exact mul_le_mul hA hB (Finset.sum_nonneg fun b _ => hZ d b)
          (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c₁ _ => hX a c₁)
    _ = (∑ a : ι, ∑ c₁ : ι, X a c₁) *
          (∑ c : ι, ∑ d : ι, Y c d) *
          (∑ d₁ : ι, ∑ b : ι, Z d₁ b) := by
        simp only [← Finset.sum_mul]; ring

private lemma gridDiffSupNorm_inv_matrix_aux {N : ℕ} [NeZero N]
    {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℝ} (hh : h ≠ 0)
    (M Minv : Grid3 N → Matrix ι ι ℝ)
    (hMinv_diff : ∀ (i : Fin 3) (a b : ι),
      gridFwdDiff h i (fun m => Minv m a b) =
        fun m => - ∑ c : ι, ∑ d : ι,
          Minv m a c *
            (gridFwdDiff h i (fun n => M n c d) m *
             gridShiftPos i (fun n => Minv n d b) m))
    {B_inv : ℝ} (hB_inv : 0 ≤ B_inv)
    (hinv0 : ∑ a : ι, ∑ b : ι, gridSupNorm (fun m => Minv m a b) ≤ B_inv)
    (r : ℕ) {B_M : ℝ} (hB_M : 0 ≤ B_M)
    (hM_bd : ∑ a : ι, ∑ b : ι, gridDiffSupNorm h r (fun m => M m a b) ≤ B_M) :
    ∑ a : ι, ∑ b : ι, gridDiffSupNorm h r (fun m => Minv m a b) ≤
      invMatrixSupBound B_inv r B_M := by
  induction r with
  | zero =>
      have h0_eq : ∀ u : Grid3 N → ℝ, gridDiffSupNorm h 0 u = gridSupNorm u := by
        intro u
        dsimp only [gridDiffSupNorm, multiIndicesUpTo3]
        rw [Finset.range_one, Finset.singleton_biUnion]
        dsimp only [multiIndicesExact3]
        rw [Finset.sum_singleton]
        rfl
      simp_rw [h0_eq]
      exact hinv0
  | succ r ih =>
      have hM_prev : ∑ a : ι, ∑ b : ι, gridDiffSupNorm h r (fun m => M m a b) ≤ B_M :=
        le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          gridDiffSupNorm_mono h (Nat.le_succ r) _) hM_bd
      have hI_prev := ih hM_prev
      let I_r : ℝ := invMatrixSupBound B_inv r B_M
      have hIr_nn : 0 ≤ I_r := invMatrixSupBound_nonneg hB_inv r hB_M
      let C_mul : ℝ := ((multiIndicesUpTo3 r).card : ℝ) * (2 : ℝ) ^ r
      have hCmul_nn : 0 ≤ C_mul := by dsimp only [C_mul]; positivity
      have hdir : ∀ i : Fin 3,
          ∑ a : ι, ∑ b : ι,
            gridDiffSupNorm h r (gridFwdDiff h i (fun m => Minv m a b)) ≤
          C_mul ^ 2 * I_r ^ 2 * B_M := by
        intro i
        have hentry : ∀ a b : ι,
            gridDiffSupNorm h r (gridFwdDiff h i (fun m => Minv m a b)) ≤
              C_mul ^ 2 *
                ∑ c : ι, ∑ d : ι,
                  gridDiffSupNorm h r (fun m => Minv m a c) *
                  gridDiffSupNorm h (r + 1) (fun m => M m c d) *
                  gridDiffSupNorm h r (fun m => Minv m d b) := by
          intro a b
          rw [hMinv_diff i a b, gridDiffSupNorm_neg]
          refine le_trans (gridDiffSupNorm_finset_sum_le Finset.univ h r _) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun c _ => ?_
          refine le_trans (gridDiffSupNorm_finset_sum_le Finset.univ h r _) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d _ => ?_
          have hm1 := gridDiffSupNorm_mul_le hh r
            (fun m => Minv m a c)
            (fun m => gridFwdDiff h i (fun n => M n c d) m *
              gridShiftPos i (fun n => Minv n d b) m)
          have hm2 := gridDiffSupNorm_mul_le hh r
            (gridFwdDiff h i (fun n => M n c d))
            (gridShiftPos i (fun n => Minv n d b))
          have hdM_le := gridDiffSupNorm_fwdDiff_le h r i (fun n => M n c d)
          have hsI_le := gridDiffSupNorm_shiftPos_le h r i (fun n => Minv n d b)
          have hm2' :
              gridDiffSupNorm h r
                (fun m => gridFwdDiff h i (fun n => M n c d) m *
                  gridShiftPos i (fun n => Minv n d b) m) ≤
              C_mul * gridDiffSupNorm h (r + 1) (fun n => M n c d) *
                gridDiffSupNorm h r (fun n => Minv n d b) := by
            calc gridDiffSupNorm h r
                    (fun m => gridFwdDiff h i (fun n => M n c d) m *
                      gridShiftPos i (fun n => Minv n d b) m)
                ≤ C_mul *
                    (gridDiffSupNorm h r (gridFwdDiff h i (fun n => M n c d)) *
                     gridDiffSupNorm h r (gridShiftPos i (fun n => Minv n d b))) := by
                  dsimp only [C_mul]; linarith [hm2]
              _ ≤ C_mul *
                    (gridDiffSupNorm h (r + 1) (fun n => M n c d) *
                     gridDiffSupNorm h r (fun n => Minv n d b)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hdM_le hsI_le (gridDiffSupNorm_nonneg _ _ _)
                      (gridDiffSupNorm_nonneg _ _ _)) hCmul_nn
              _ = C_mul * gridDiffSupNorm h (r + 1) (fun n => M n c d) *
                    gridDiffSupNorm h r (fun n => Minv n d b) := by ring
          calc gridDiffSupNorm h r
                  (fun m => Minv m a c *
                    (gridFwdDiff h i (fun n => M n c d) m *
                     gridShiftPos i (fun n => Minv n d b) m))
              ≤ (C_mul * gridDiffSupNorm h r (fun m => Minv m a c)) *
                  gridDiffSupNorm h r
                    (fun m => gridFwdDiff h i (fun n => M n c d) m *
                      gridShiftPos i (fun n => Minv n d b) m) := hm1
            _ ≤ (C_mul * gridDiffSupNorm h r (fun m => Minv m a c)) *
                  (C_mul * gridDiffSupNorm h (r + 1) (fun n => M n c d) *
                    gridDiffSupNorm h r (fun n => Minv n d b)) :=
                mul_le_mul_of_nonneg_left hm2'
                  (mul_nonneg hCmul_nn (gridDiffSupNorm_nonneg _ _ _))
            _ = C_mul ^ 2 *
                  (gridDiffSupNorm h r (fun m => Minv m a c) *
                   gridDiffSupNorm h (r + 1) (fun m => M m c d) *
                   gridDiffSupNorm h r (fun n => Minv n d b)) := by ring
        calc ∑ a : ι, ∑ b : ι,
                gridDiffSupNorm h r (gridFwdDiff h i (fun m => Minv m a b))
            ≤ ∑ a : ι, ∑ b : ι,
                C_mul ^ 2 *
                  ∑ c : ι, ∑ d : ι,
                    gridDiffSupNorm h r (fun m => Minv m a c) *
                    gridDiffSupNorm h (r + 1) (fun m => M m c d) *
                    gridDiffSupNorm h r (fun m => Minv m d b) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b
          _ ≤ C_mul ^ 2 *
                ((∑ a : ι, ∑ c : ι, gridDiffSupNorm h r (fun m => Minv m a c)) *
                 (∑ c' : ι, ∑ d' : ι, gridDiffSupNorm h (r + 1) (fun m => M m c' d')) *
                 (∑ d'' : ι, ∑ b : ι, gridDiffSupNorm h r (fun m => Minv m d'' b))) := by
              simp_rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left
                (four_index_matrix_sum_le _ _ _
                  (fun _ _ => gridDiffSupNorm_nonneg _ _ _)
                  (fun _ _ => gridDiffSupNorm_nonneg _ _ _)
                  (fun _ _ => gridDiffSupNorm_nonneg _ _ _))
                (sq_nonneg C_mul)
          _ ≤ C_mul ^ 2 * (I_r * B_M * I_r) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C_mul)
              have h12 :
                  (∑ a : ι, ∑ c : ι, gridDiffSupNorm h r (fun m => Minv m a c)) *
                    (∑ c' : ι, ∑ d' : ι, gridDiffSupNorm h (r + 1) (fun m => M m c' d')) ≤
                  I_r * B_M :=
                mul_le_mul hI_prev hM_bd
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                    gridDiffSupNorm_nonneg _ _ _) hIr_nn
              exact mul_le_mul h12 hI_prev
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                  gridDiffSupNorm_nonneg _ _ _) (mul_nonneg hIr_nn hB_M)
          _ = C_mul ^ 2 * I_r ^ 2 * B_M := by ring
      calc ∑ a : ι, ∑ b : ι, gridDiffSupNorm h (r + 1) (fun m => Minv m a b)
          ≤ ∑ a : ι, ∑ b : ι,
              (gridSupNorm (fun m => Minv m a b) +
               ∑ i : Fin 3, gridDiffSupNorm h r (gridFwdDiff h i (fun m => Minv m a b))) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              gridDiffSupNorm_succ_le h r _
        _ = (∑ a : ι, ∑ b : ι, gridSupNorm (fun m => Minv m a b)) +
              ∑ i : Fin 3, ∑ a : ι, ∑ b : ι,
                gridDiffSupNorm h r (gridFwdDiff h i (fun m => Minv m a b)) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            exact sum_swap_third_to_front _
        _ ≤ B_inv + ∑ _i : Fin 3, (C_mul ^ 2 * I_r ^ 2 * B_M) :=
            add_le_add hinv0 (Finset.sum_le_sum fun i _ => hdir i)
        _ = invMatrixSupBound B_inv (r + 1) B_M := by
            dsimp only [invMatrixSupBound, I_r, C_mul]
            simp only [Fin.sum_univ_three]
            ring

/-- Uniform mesh-independent `W^{r, ∞}_h` bound on `(M m)⁻¹` from `W^{r, ∞}_h` control of `M`
and `L^∞` control of `M⁻¹`. -/
lemma gridDiffSupNorm_inv_matrix_le {N : ℕ} [NeZero N]
    {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℝ} (hh : h ≠ 0)
    {M : Grid3 N → Matrix ι ι ℝ} (hdet : ∀ m : Grid3 N, IsUnit (M m).det)
    {B_inv : ℝ} (hB_inv : 0 ≤ B_inv)
    (hinv0 : ∑ a : ι, ∑ b : ι, gridSupNorm (fun m => (M m)⁻¹ a b) ≤ B_inv)
    (r : ℕ) {B_M : ℝ} (hB_M : 0 ≤ B_M)
    (hM_bd : ∑ a : ι, ∑ b : ι, gridDiffSupNorm h r (fun m => M m a b) ≤ B_M) :
    ∑ a : ι, ∑ b : ι, gridDiffSupNorm h r (fun m => (M m)⁻¹ a b) ≤
      invMatrixSupBound B_inv r B_M := by
  refine gridDiffSupNorm_inv_matrix_aux hh M (fun m => (M m)⁻¹) ?_ hB_inv hinv0 r hB_M hM_bd
  intro i a b
  funext m
  rw [gridFwdDiff_inv_matrix h i hdet m a b]
  dsimp only [Matrix.mul_apply, Matrix.of_apply, gridShiftPos]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_mul, mul_assoc]

/-- Explicit recursive `H^k_h` tame linear upper-bound coefficient for discrete matrix inverses. -/
def invMatrixSobolevCoeff (P_box B_inv : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => (2 * P_box) ^ ((3 : ℝ) / 2) * B_inv
  | k + 1, B_M_sup =>
    let K_prev := invMatrixSobolevCoeff P_box B_inv k B_M_sup
    let I_sup := invMatrixSupBound B_inv ((k + 2) / 2) B_M_sup
    let C_tame := ((multiIndicesUpTo3 k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k
    let C_mul := ((multiIndicesUpTo3 (k / 2)).card : ℝ) * (2 : ℝ) ^ (k / 2)
    (2 * P_box) ^ ((3 : ℝ) / 2) * B_inv +
      3 * C_tame *
        (I_sup * C_tame * (B_M_sup * K_prev + I_sup) +
         K_prev * C_mul * B_M_sup * I_sup)

lemma invMatrixSobolevCoeff_nonneg {P_box B_inv : ℝ} (hP : 0 < P_box) (hB_inv : 0 ≤ B_inv)
    (k : ℕ) {B_M_sup : ℝ} (hB_M : 0 ≤ B_M_sup) :
    0 ≤ invMatrixSobolevCoeff P_box B_inv k B_M_sup := by
  induction k with
  | zero =>
      dsimp only [invMatrixSobolevCoeff]
      positivity
  | succ k ih =>
      dsimp only [invMatrixSobolevCoeff]
      have hI : 0 ≤ invMatrixSupBound B_inv ((k + 2) / 2) B_M_sup :=
        invMatrixSupBound_nonneg hB_inv _ hB_M
      positivity

private lemma gridSobolevNorm_inv_matrix_entry_step {N : ℕ} [NeZero N]
    {ι : Type} [Fintype ι] {h : ℝ} (hh_pos : 0 < h)
    (M Minv : Grid3 N → Matrix ι ι ℝ) (k : ℕ) (i : Fin 3) (a b : ι)
    (hdiff : gridFwdDiff h i (fun m => Minv m a b) =
      fun m => - ∑ c : ι, ∑ d : ι,
        Minv m a c *
          (gridFwdDiff h i (fun n => M n c d) m *
           gridShiftPos i (fun n => Minv n d b) m)) :
    let C_tame : ℝ := ((multiIndicesUpTo3 k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k
    let C_mul : ℝ := ((multiIndicesUpTo3 (k / 2)).card : ℝ) * (2 : ℝ) ^ (k / 2)
    gridSobolevNorm h k (gridFwdDiff h i (fun m => Minv m a b)) ≤
      ∑ c : ι, ∑ d : ι,
        ((C_tame * C_tame) *
            (gridDiffSupNorm h (k / 2) (fun m => Minv m a c) *
             gridDiffSupNorm h ((k + 2) / 2) (fun m => M m c d) *
             gridSobolevNorm h k (fun m => Minv m d b)) +
         (C_tame * C_tame) *
            (gridDiffSupNorm h (k / 2) (fun m => Minv m a c) *
             gridSobolevNorm h (k + 1) (fun m => M m c d) *
             gridDiffSupNorm h (k / 2) (fun m => Minv m d b)) +
         (C_tame * C_mul) *
            (gridSobolevNorm h k (fun m => Minv m a c) *
             gridDiffSupNorm h ((k + 2) / 2) (fun m => M m c d) *
             gridDiffSupNorm h (k / 2) (fun m => Minv m d b))) := by
  intro C_tame C_mul
  have hCtame_nn : 0 ≤ C_tame := by dsimp only [C_tame]; positivity
  have hCmul_nn : 0 ≤ C_mul := by dsimp only [C_mul]; positivity
  have hdiv_eq : k / 2 + 1 = (k + 2) / 2 := by omega
  rw [hdiff, gridSobolevNorm_neg]
  refine le_trans (gridSobolevNorm_finset_sum_le Finset.univ hh_pos.le k _) ?_
  refine Finset.sum_le_sum fun c _ => ?_
  refine le_trans (gridSobolevNorm_finset_sum_le Finset.univ hh_pos.le k _) ?_
  refine Finset.sum_le_sum fun d _ => ?_
  let f1 := fun m => Minv m a c
  let f2 := gridFwdDiff h i (fun n => M n c d)
  let f3 := gridShiftPos i (fun n => Minv n d b)
  have ht1 := gridSobolevNorm_mul_tame hh_pos k f1 (fun m => f2 m * f3 m)
  have ht2 := gridSobolevNorm_mul_tame hh_pos k f2 f3
  have hs23 := gridDiffSupNorm_mul_le hh_pos.ne' (k / 2) f2 f3
  have hf2_sup : gridDiffSupNorm h (k / 2) f2 ≤
      gridDiffSupNorm h ((k + 2) / 2) (fun n => M n c d) := by
    rw [← hdiv_eq]; exact gridDiffSupNorm_fwdDiff_le h (k / 2) i _
  have hf2_h2 : gridSobolevNorm h k f2 ≤
      gridSobolevNorm h (k + 1) (fun n => M n c d) :=
    gridSobolevNorm_fwdDiff_le h k i _
  have hf3_sup : gridDiffSupNorm h (k / 2) f3 ≤
      gridDiffSupNorm h (k / 2) (fun n => Minv n d b) :=
    gridDiffSupNorm_shiftPos_le h (k / 2) i _
  have hf3_h2 : gridSobolevNorm h k f3 =
      gridSobolevNorm h k (fun n => Minv n d b) :=
    gridSobolevNorm_shiftPos h k i _
  have ht2' :
      gridSobolevNorm h k (fun m => f2 m * f3 m) ≤
        C_tame *
          (gridDiffSupNorm h ((k + 2) / 2) (fun n => M n c d) *
             gridSobolevNorm h k (fun n => Minv n d b) +
           gridSobolevNorm h (k + 1) (fun n => M n c d) *
             gridDiffSupNorm h (k / 2) (fun n => Minv n d b)) := by
    dsimp only at ht2
    rw [hf3_h2] at ht2
    refine le_trans ht2 (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCtame_nn)
    · exact mul_le_mul_of_nonneg_right hf2_sup (gridSobolevNorm_nonneg _ _ _)
    · exact mul_le_mul hf2_h2 hf3_sup (gridDiffSupNorm_nonneg _ _ _)
        (gridSobolevNorm_nonneg _ _ _)
  have hs23' :
      gridDiffSupNorm h (k / 2) (fun m => f2 m * f3 m) ≤
        C_mul * gridDiffSupNorm h ((k + 2) / 2) (fun n => M n c d) *
          gridDiffSupNorm h (k / 2) (fun n => Minv n d b) := by
    calc gridDiffSupNorm h (k / 2) (fun m => f2 m * f3 m)
        ≤ C_mul * (gridDiffSupNorm h (k / 2) f2 * gridDiffSupNorm h (k / 2) f3) := by
          dsimp only [C_mul]; linarith [hs23]
      _ ≤ C_mul *
            (gridDiffSupNorm h ((k + 2) / 2) (fun n => M n c d) *
             gridDiffSupNorm h (k / 2) (fun n => Minv n d b)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hf2_sup hf3_sup (gridDiffSupNorm_nonneg _ _ _)
              (gridDiffSupNorm_nonneg _ _ _)) hCmul_nn
      _ = C_mul * gridDiffSupNorm h ((k + 2) / 2) (fun n => M n c d) *
            gridDiffSupNorm h (k / 2) (fun n => Minv n d b) := by ring
  dsimp only at ht1
  refine le_trans ht1 ?_
  have hcomb := mul_le_mul_of_nonneg_left
    (add_le_add
      (mul_le_mul_of_nonneg_left ht2' (gridDiffSupNorm_nonneg h (k / 2) f1))
      (mul_le_mul_of_nonneg_left hs23' (gridSobolevNorm_nonneg h k f1)))
    hCtame_nn
  refine le_trans hcomb (le_of_eq ?_)
  dsimp only [f1]; ring

private lemma four_sum_add3_factor {ι : Type} [Fintype ι]
    (C1 C2 C3 : ℝ) (F1 F2 F3 : ι → ι → ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      (C1 * F1 a b c d + C2 * F2 a b c d + C3 * F3 a b c d)) =
    C1 * (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, F1 a b c d) +
    C2 * (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, F2 a b c d) +
    C3 * (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, F3 a b c d) := by
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma gridSobolevNorm_inv_matrix_dir_step {N : ℕ} [NeZero N]
    {ι : Type} [Fintype ι] {h : ℝ} (hh_pos : 0 < h)
    (M Minv : Grid3 N → Matrix ι ι ℝ) (k : ℕ) (i : Fin 3)
    (hdiff : ∀ a b : ι, gridFwdDiff h i (fun m => Minv m a b) =
      fun m => - ∑ c : ι, ∑ d : ι,
        Minv m a c *
          (gridFwdDiff h i (fun n => M n c d) m *
           gridShiftPos i (fun n => Minv n d b) m))
    {I_sup B_M_sup K_prev A2 : ℝ}
    (hIsup_nn : 0 ≤ I_sup) (hB_M : 0 ≤ B_M_sup) (hKprev_nn : 0 ≤ K_prev) (hA2_nn : 0 ≤ A2)
    (hIsup_k2 : ∑ a : ι, ∑ b : ι, gridDiffSupNorm h (k / 2) (fun m => Minv m a b) ≤ I_sup)
    (hM_sup : ∑ a : ι, ∑ b : ι, gridDiffSupNorm h ((k + 2) / 2) (fun m => M m a b) ≤ B_M_sup)
    (hM_h2 : ∑ a : ι, ∑ b : ι, gridSobolevNorm h (k + 1) (fun m => M m a b) ≤ A2)
    (hI2_le : ∑ a : ι, ∑ b : ι, gridSobolevNorm h k (fun m => Minv m a b) ≤ K_prev * (1 + A2)) :
    let C_tame : ℝ := ((multiIndicesUpTo3 k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k
    let C_mul : ℝ := ((multiIndicesUpTo3 (k / 2)).card : ℝ) * (2 : ℝ) ^ (k / 2)
    ∑ a : ι, ∑ b : ι, gridSobolevNorm h k (gridFwdDiff h i (fun m => Minv m a b)) ≤
      C_tame *
        (I_sup * C_tame * (B_M_sup * K_prev + I_sup) +
         K_prev * C_mul * B_M_sup * I_sup) * (1 + A2) := by
  intro C_tame C_mul
  have hCtame_nn : 0 ≤ C_tame := by dsimp only [C_tame]; positivity
  have hCmul_nn : 0 ≤ C_mul := by dsimp only [C_mul]; positivity
  have hsum_entry :
      ∑ a : ι, ∑ b : ι, gridSobolevNorm h k (gridFwdDiff h i (fun m => Minv m a b)) ≤
        (C_tame * C_tame) *
          (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
            gridDiffSupNorm h (k / 2) (fun m => Minv m a c) *
            gridDiffSupNorm h ((k + 2) / 2) (fun m => M m c d) *
            gridSobolevNorm h k (fun m => Minv m d b)) +
        (C_tame * C_tame) *
          (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
            gridDiffSupNorm h (k / 2) (fun m => Minv m a c) *
            gridSobolevNorm h (k + 1) (fun m => M m c d) *
            gridDiffSupNorm h (k / 2) (fun m => Minv m d b)) +
        (C_tame * C_mul) *
          (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
            gridSobolevNorm h k (fun m => Minv m a c) *
            gridDiffSupNorm h ((k + 2) / 2) (fun m => M m c d) *
            gridDiffSupNorm h (k / 2) (fun m => Minv m d b)) := by
    rw [← four_sum_add3_factor]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      gridSobolevNorm_inv_matrix_entry_step hh_pos M Minv k i a b (hdiff a b)
  have hS1 :
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        gridDiffSupNorm h (k / 2) (fun m => Minv m a c) *
        gridDiffSupNorm h ((k + 2) / 2) (fun m => M m c d) *
        gridSobolevNorm h k (fun m => Minv m d b) ≤
      I_sup * B_M_sup * (K_prev * (1 + A2)) := by
    refine le_trans (four_index_matrix_sum_le _ _ _
      (fun _ _ => gridDiffSupNorm_nonneg _ _ _)
      (fun _ _ => gridDiffSupNorm_nonneg _ _ _)
      (fun _ _ => gridSobolevNorm_nonneg _ _ _)) ?_
    have h12 := mul_le_mul hIsup_k2 hM_sup
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _)
      hIsup_nn
    exact mul_le_mul h12 hI2_le
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridSobolevNorm_nonneg _ _ _)
      (mul_nonneg hIsup_nn hB_M)
  have hS2 :
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        gridDiffSupNorm h (k / 2) (fun m => Minv m a c) *
        gridSobolevNorm h (k + 1) (fun m => M m c d) *
        gridDiffSupNorm h (k / 2) (fun m => Minv m d b) ≤
      I_sup * (1 + A2) * I_sup := by
    refine le_trans (four_index_matrix_sum_le _ _ _
      (fun _ _ => gridDiffSupNorm_nonneg _ _ _)
      (fun _ _ => gridSobolevNorm_nonneg _ _ _)
      (fun _ _ => gridDiffSupNorm_nonneg _ _ _)) ?_
    have hA_le : ∑ c : ι, ∑ d : ι, gridSobolevNorm h (k + 1) (fun m => M m c d) ≤ 1 + A2 := by
      linarith [hM_h2]
    have h12 := mul_le_mul hIsup_k2 hA_le
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridSobolevNorm_nonneg _ _ _)
      hIsup_nn
    exact mul_le_mul h12 hIsup_k2
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _)
      (mul_nonneg hIsup_nn (by linarith))
  have hS3 :
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        gridSobolevNorm h k (fun m => Minv m a c) *
        gridDiffSupNorm h ((k + 2) / 2) (fun m => M m c d) *
        gridDiffSupNorm h (k / 2) (fun m => Minv m d b) ≤
      (K_prev * (1 + A2)) * B_M_sup * I_sup := by
    refine le_trans (four_index_matrix_sum_le _ _ _
      (fun _ _ => gridSobolevNorm_nonneg _ _ _)
      (fun _ _ => gridDiffSupNorm_nonneg _ _ _)
      (fun _ _ => gridDiffSupNorm_nonneg _ _ _)) ?_
    have h12 := mul_le_mul hI2_le hM_sup
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _)
      (mul_nonneg hKprev_nn (by linarith))
    exact mul_le_mul h12 hIsup_k2
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _)
      (mul_nonneg (mul_nonneg hKprev_nn (by linarith)) hB_M)
  exact three_term_linear_bound _ _ _ _ C_tame C_mul I_sup B_M_sup K_prev A2
    hCtame_nn hCmul_nn hsum_entry hS1 hS2 hS3

private lemma gridSobolevNorm_inv_matrix_tame_aux {N : ℕ} [NeZero N] {P_box : ℝ} (hP : 0 < P_box)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M Minv : Grid3 N → Matrix ι ι ℝ)
    (hMinv_diff : ∀ (i : Fin 3) (a b : ι),
      gridFwdDiff (2 * P_box / (N : ℝ)) i (fun m => Minv m a b) =
        fun m => - ∑ c : ι, ∑ d : ι,
          Minv m a c *
            (gridFwdDiff (2 * P_box / (N : ℝ)) i (fun n => M n c d) m *
             gridShiftPos i (fun n => Minv n d b) m))
    {B_inv : ℝ} (hB_inv : 0 ≤ B_inv)
    (hinv0 : ∑ a : ι, ∑ b : ι, gridSupNorm (fun m => Minv m a b) ≤ B_inv)
    (k : ℕ) {B_M_sup : ℝ} (hB_M : 0 ≤ B_M_sup)
    (hM_sup : ∑ a : ι, ∑ b : ι, gridDiffSupNorm (2 * P_box / (N : ℝ)) ((k + 1) / 2)
      (fun m => M m a b) ≤ B_M_sup) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    ∑ a : ι, ∑ b : ι, gridSobolevNorm h k (fun m => Minv m a b) ≤
      invMatrixSobolevCoeff P_box B_inv k B_M_sup *
        (1 + ∑ a : ι, ∑ b : ι, gridSobolevNorm h k (fun m => M m a b)) := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have h1_l2 : gridL2Norm h (fun _ : Grid3 N => (1 : ℝ)) = (2 * P_box) ^ ((3 : ℝ) / 2) := by
    dsimp only [gridL2Norm, gridL2Sq]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, gridCard_eq, nsmul_eq_mul, mul_one]
    have hvol : h ^ 3 * ((N ^ 3 : ℕ) : ℝ) = (2 * P_box) ^ 3 := by
      push_cast; dsimp only [h]; field_simp [hN_pos.ne']
    rw [hvol, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * P_box) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hl2_zero_bd :
      ∑ a : ι, ∑ b : ι, gridL2Norm h (fun m => Minv m a b) ≤
        (2 * P_box) ^ ((3 : ℝ) / 2) * B_inv := by
    calc ∑ a : ι, ∑ b : ι, gridL2Norm h (fun m => Minv m a b)
        ≤ ∑ a : ι, ∑ b : ι,
            gridSupNorm (fun m => Minv m a b) * (2 * P_box) ^ ((3 : ℝ) / 2) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have hp := gridL2Norm_pointwise_mul_le hh_pos.le
            (fun m => Minv m a b) (fun _ => (1 : ℝ))
          simp only [mul_one, h1_l2] at hp
          exact hp
      _ = (∑ a : ι, ∑ b : ι, gridSupNorm (fun m => Minv m a b)) *
            (2 * P_box) ^ ((3 : ℝ) / 2) := by
          simp only [← Finset.sum_mul]
      _ ≤ B_inv * (2 * P_box) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hinv0 (Real.rpow_nonneg (by positivity) _)
      _ = (2 * P_box) ^ ((3 : ℝ) / 2) * B_inv := mul_comm _ _
  induction k with
  | zero =>
      have h0_eq : ∀ u : Grid3 N → ℝ, gridSobolevNorm h 0 u = gridL2Norm h u := by
        intro u
        dsimp only [gridSobolevNorm, multiIndicesUpTo3]
        rw [Finset.range_one, Finset.singleton_biUnion]
        dsimp only [multiIndicesExact3]
        rw [Finset.sum_singleton]
        rfl
      simp_rw [h0_eq]
      dsimp only [invMatrixSobolevCoeff]
      have hA_nn : 0 ≤ ∑ a : ι, ∑ b : ι, gridL2Norm h (fun m => M m a b) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridL2Norm_nonneg _ _
      have hK0_nn : 0 ≤ (2 * P_box) ^ ((3 : ℝ) / 2) * B_inv := by positivity
      nlinarith [hl2_zero_bd, hA_nn, hK0_nn]
  | succ k ih =>
      have hhalf_le : (k + 1) / 2 ≤ (k + 2) / 2 := Nat.div_le_div_right (by omega)
      have hM_sup_prev :
          ∑ a : ι, ∑ b : ι, gridDiffSupNorm h ((k + 1) / 2) (fun m => M m a b) ≤ B_M_sup :=
        le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          gridDiffSupNorm_mono h hhalf_le _) hM_sup
      have hI_h2_prev := ih hM_sup_prev
      let A2 : ℝ := ∑ a : ι, ∑ b : ι, gridSobolevNorm h (k + 1) (fun m => M m a b)
      have hA2_nn : 0 ≤ A2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridSobolevNorm_nonneg _ _ _
      have hA2_mono :
          ∑ a : ι, ∑ b : ι, gridSobolevNorm h k (fun m => M m a b) ≤ A2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          gridSobolevNorm_mono h (Nat.le_succ k) _
      let K_prev : ℝ := invMatrixSobolevCoeff P_box B_inv k B_M_sup
      have hKprev_nn : 0 ≤ K_prev := invMatrixSobolevCoeff_nonneg hP hB_inv k hB_M
      have hI2_le :
          ∑ a : ι, ∑ b : ι, gridSobolevNorm h k (fun m => Minv m a b) ≤
            K_prev * (1 + A2) :=
        le_trans hI_h2_prev (mul_le_mul_of_nonneg_left (by linarith [hA2_mono]) hKprev_nn)
      let I_sup : ℝ := invMatrixSupBound B_inv ((k + 2) / 2) B_M_sup
      have hIsup_nn : 0 ≤ I_sup := invMatrixSupBound_nonneg hB_inv _ hB_M
      have hIsup_bd :
          ∑ a : ι, ∑ b : ι, gridDiffSupNorm h ((k + 2) / 2) (fun m => Minv m a b) ≤ I_sup :=
        gridDiffSupNorm_inv_matrix_aux hh_pos.ne' M Minv hMinv_diff hB_inv hinv0
          ((k + 2) / 2) hB_M hM_sup
      have hIsup_k2 :
          ∑ a : ι, ∑ b : ι, gridDiffSupNorm h (k / 2) (fun m => Minv m a b) ≤ I_sup :=
        le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          gridDiffSupNorm_mono h (by omega : k / 2 ≤ (k + 2) / 2) _) hIsup_bd
      let C_tame : ℝ := ((multiIndicesUpTo3 k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k
      let C_mul : ℝ := ((multiIndicesUpTo3 (k / 2)).card : ℝ) * (2 : ℝ) ^ (k / 2)
      calc ∑ a : ι, ∑ b : ι, gridSobolevNorm h (k + 1) (fun m => Minv m a b)
          ≤ ∑ a : ι, ∑ b : ι,
              (gridL2Norm h (fun m => Minv m a b) +
               ∑ i : Fin 3, gridSobolevNorm h k (gridFwdDiff h i (fun m => Minv m a b))) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              gridSobolevNorm_succ_le h k _
        _ = (∑ a : ι, ∑ b : ι, gridL2Norm h (fun m => Minv m a b)) +
              ∑ i : Fin 3, ∑ a : ι, ∑ b : ι,
                gridSobolevNorm h k (gridFwdDiff h i (fun m => Minv m a b)) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            exact sum_swap_third_to_front _
        _ ≤ (2 * P_box) ^ ((3 : ℝ) / 2) * B_inv * (1 + A2) +
              ∑ _i : Fin 3,
                (C_tame *
                  (I_sup * C_tame * (B_M_sup * K_prev + I_sup) +
                   K_prev * C_mul * B_M_sup * I_sup) * (1 + A2)) := by
            refine add_le_add ?_ (Finset.sum_le_sum fun i _ =>
              gridSobolevNorm_inv_matrix_dir_step hh_pos M Minv k i (hMinv_diff i)
                hIsup_nn hB_M hKprev_nn hA2_nn hIsup_k2 hM_sup le_rfl hI2_le)
            have hK0_nn : 0 ≤ (2 * P_box) ^ ((3 : ℝ) / 2) * B_inv := by positivity
            nlinarith [hl2_zero_bd, hA2_nn, hK0_nn]
        _ = invMatrixSobolevCoeff P_box B_inv (k + 1) B_M_sup * (1 + A2) := by
            dsimp only [invMatrixSobolevCoeff, K_prev, I_sup, C_tame, C_mul]
            simp only [Fin.sum_univ_three]
            ring

/-- **Universal Tame `H^k_h` Discrete Matrix-Inverse Estimate (`gridSobolevNorm_inv_matrix_tame`)**:
For every `k : ℕ`, whenever `∑_{a, b} ‖(M ·)⁻¹ a b‖_∞ ≤ B_inv` and
`∑_{a, b} ‖M · a b‖_{W^{⌊(k+1)/2⌋, ∞}_h} ≤ B_M_sup`, the `H^k_h` Sobolev norm of `M⁻¹` is bounded
**linearly** in `‖M‖_{H^k_h}`:
`∑_{a, b} ‖(M ·)⁻¹ a b‖_{H^k_h} ≤ invMatrixSobolevCoeff P_box B_inv k B_M_sup *
  (1 + ∑_{a, b} ‖M · a b‖_{H^k_h})`,
with coefficient completely independent of mesh size `N`! -/
theorem gridSobolevNorm_inv_matrix_tame {N : ℕ} [NeZero N] {P_box : ℝ} (hP : 0 < P_box)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Grid3 N → Matrix ι ι ℝ} (hdet : ∀ m : Grid3 N, IsUnit (M m).det)
    {B_inv : ℝ} (hB_inv : 0 ≤ B_inv)
    (hinv0 : ∑ a : ι, ∑ b : ι, gridSupNorm (fun m => (M m)⁻¹ a b) ≤ B_inv)
    (k : ℕ) {B_M_sup : ℝ} (hB_M : 0 ≤ B_M_sup)
    (hM_sup : ∑ a : ι, ∑ b : ι, gridDiffSupNorm (2 * P_box / (N : ℝ)) ((k + 1) / 2)
      (fun m => M m a b) ≤ B_M_sup) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    ∑ a : ι, ∑ b : ι, gridSobolevNorm h k (fun m => (M m)⁻¹ a b) ≤
      invMatrixSobolevCoeff P_box B_inv k B_M_sup *
        (1 + ∑ a : ι, ∑ b : ι, gridSobolevNorm h k (fun m => M m a b)) := by
  refine gridSobolevNorm_inv_matrix_tame_aux hP M (fun m => (M m)⁻¹) ?_
    hB_inv hinv0 k hB_M hM_sup
  intro i a b
  funext m
  rw [gridFwdDiff_inv_matrix (2 * P_box / (N : ℝ)) i hdet m a b]
  dsimp only [Matrix.mul_apply, Matrix.of_apply, gridShiftPos]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_mul, mul_assoc]


/-! ### 5. Finite-Dimensional Periodic ODE Evolution, Uniform Lifespan, and Continuum Extraction

#### 5A. Discrete State Space, Source Term, and Smooth Finite-Grid ODE Flow on an Open Ball -/

/-- Discrete first-order reduced-wave state `w = (g, p, q_0, q_1, q_2)` on `Grid3 N`:
`w m 0` is the `4 × 4` metric matrix `g(m)`, `w m 1` is `p(m) = ∂_0 g(m)`, and
`w m (qSlotIdx5 i)` (`i : Fin 3`, slots `2, 3, 4`) is `q_i(m) = ∂_{i+1} g(m)`. -/
abbrev GridWaveState (N : ℕ) : Type :=
  Grid3 N → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ

/-- Reconstruct the `4` spacetime first-derivative matrices `(p, q_0, q_1, q_2)` at a node from a
5-slot node value `W : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ` (symmetrizing each slot so `dG` is
unconditionally symmetric). -/
def dGFromNode5 (W : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun a =>
    if ha : a = 0 then symPart4 (W 1)
    else symPart4 (W (qSlotIdx5 ⟨a.val - 1, by
      have h0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
      omega⟩))

lemma dGFromNode5_zero (W : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ) :
    dGFromNode5 W 0 = symPart4 (W 1) := by
  dsimp only [dGFromNode5]; simp

lemma dGFromNode5_spatial (W : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 3) :
    dGFromNode5 W (spatialIdx4 i) = symPart4 (W (qSlotIdx5 i)) := by
  dsimp only [dGFromNode5, spatialIdx4]
  have hne : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [hne, ↓reduceDIte]
  congr 2

lemma dGFromNode5_isSymm (W : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4) :
    (dGFromNode5 W a).IsSymm := by
  dsimp only [dGFromNode5]
  split_ifs <;> exact symPart4_isSymm _

/-- Pointwise 5-slot source vector `F_src(z, W)_{·, αβ}` for `A⁰ ∂_s w + ∑_k A^k ∂_{k+1} w = F_src`:
slot `0` is `(symPart4 (W 1)) α β`, slot `1` is
`-2 * reducedRicciSymLower4 (symPart4 (W 0)) (symPart4 (W 0))⁻¹ (dGFromNode5 W) (P z) (∂P z) α β`,
and slots `2, 3, 4` are `0`. -/
def redWaveNodeSource5 (P : SpacetimePt4 → Fin 4 → ℝ) (z : SpacetimePt4)
    (W : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ) :
    Fin 5 → Matrix (Fin 4) (Fin 4) ℝ :=
  let G := symPart4 (W 0)
  let G_inv := G⁻¹
  let dG := dGFromNode5 W
  let P_val : Fin 4 → ℝ := P z
  let dP_val : Fin 4 → Fin 4 → ℝ := fun a lam => pderivE4 a (fun q => P q lam) z
  fun c => Matrix.of fun α β =>
    if c = 0 then symPart4 (W 1) α β
    else if c = 1 then -2 * reducedRicciSymLower4 G G_inv dG P_val dP_val α β
    else 0

lemma redWaveNodeSource5_isSymm (P : SpacetimePt4 → Fin 4 → ℝ) (z : SpacetimePt4)
    (W : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 5) :
    (redWaveNodeSource5 P z W c).IsSymm := by
  ext α β
  dsimp only [Matrix.transpose_apply, redWaveNodeSource5, Matrix.of_apply]
  split_ifs with hc0 hc1
  · exact (symPart4_isSymm (W 1)).apply α β
  · rw [reducedRicciSymLower4_symm]
  · rfl

/-- Discrete spatial periodic ODE right-hand side on `Grid3 N` (`h = 2 * P_box / N`):
`(gridWaveRHS P_box N P s w m c)_{αβ} =
  ( - ∑_{k : Fin 3} ((redWaveA0 (w m 0))⁻¹ * redWaveAk (w m 0) k) (D_k w_{·, αβ}(m))
    + (redWaveA0 (w m 0))⁻¹ F_src(s, x_m, w m)_{·, αβ} )_c`. -/
def gridWaveRHS (P_box : ℝ) (N : ℕ) (P : SpacetimePt4 → Fin 4 → ℝ)
    (s : ℝ) (w : GridWaveState N) : GridWaveState N :=
  let h : ℝ := 2 * P_box / (N : ℝ)
  fun m =>
    let A0_inv : Matrix (Fin 5) (Fin 5) ℝ := (redWaveA0 (w m 0))⁻¹
    let z_m : SpacetimePt4 := mkSpacetimePt4 s (gridPoint3 P_box N m)
    let F_m : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ := redWaveNodeSource5 P z_m (w m)
    fun c => Matrix.of fun α β =>
      - (∑ k : Fin 3,
          (A0_inv * redWaveAk (w m 0) k).mulVec
            (fun d => gridCenDiff h k (fun n => w n d α β) m) c) +
      A0_inv.mulVec (fun d => F_m d α β) c

/-- Whenever `w : GridWaveState N` is entrywise symmetric (`∀ m d, (w m d).IsSymm`),
`gridWaveRHS P_box N P s w` is also entrywise symmetric (`∀ m c, (gridWaveRHS ... m c).IsSymm`). -/
lemma gridWaveRHS_isSymm_of_isSymm {P_box : ℝ} {N : ℕ} (P : SpacetimePt4 → Fin 4 → ℝ)
    (s : ℝ) {w : GridWaveState N} (hw : ∀ (m : Grid3 N) (d : Fin 5), (w m d).IsSymm)
    (m : Grid3 N) (c : Fin 5) :
    (gridWaveRHS P_box N P s w m c).IsSymm := by
  ext α β
  dsimp only [Matrix.transpose_apply, gridWaveRHS, Matrix.of_apply]
  have hcd : ∀ (k : Fin 3) (d : Fin 5),
      gridCenDiff (2 * P_box / (N : ℝ)) k (fun n => w n d β α) m =
      gridCenDiff (2 * P_box / (N : ℝ)) k (fun n => w n d α β) m := by
    intro k d
    have hfn : (fun n => w n d β α) = (fun n => w n d α β) :=
      funext fun n => (hw n d).apply α β
    rw [hfn]
  have hF : ∀ d : Fin 5,
      redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m) d β α =
      redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m) d α β :=
    fun d => (redWaveNodeSource5_isSymm P _ (w m) d).apply α β
  simp_rw [hcd, hF]

/-- Slot `0` of `gridWaveRHS` simplifies to `symPart4 (w m 1)` whenever `redWaveA0 (w m 0)` is
invertible (`matL1Norm4 (symPart4 (w m 0) - etaMat4) ≤ 1 / 5`), because row `0` of `redWaveA0` is
`e_0ᵀ` and row `0` of `redWaveAk` is `0`! -/
lemma gridWaveRHS_slot_zero {P_box : ℝ} {N : ℕ} (P : SpacetimePt4 → Fin 4 → ℝ)
    (s : ℝ) {w : GridWaveState N} {m : Grid3 N}
    (hnear : matL1Norm4 (symPart4 (w m 0) - etaMat4) ≤ 1 / 5) :
    gridWaveRHS P_box N P s w m 0 = symPart4 (w m 1) := by
  have hunit : IsUnit (redWaveA0 (w m 0)).det :=
    (redWaveA0_posDef_and_quad_bounds hnear).2.2
  have hrow0 : ∀ c : Fin 5, redWaveA0 (w m 0) 0 c = if c = 0 then 1 else 0 := by
    intro c
    dsimp only [redWaveA0, Matrix.of_apply]
    fin_cases c <;> simp
  have hinv_row0 : ∀ b : Fin 5, (redWaveA0 (w m 0))⁻¹ 0 b = if b = 0 then 1 else 0 := by
    intro b
    have hm2 := congrFun (congrFun (Matrix.mul_nonsing_inv (redWaveA0 (w m 0)) hunit) 0) b
    dsimp only [Matrix.mul_apply, Matrix.one_apply] at hm2
    simp_rw [hrow0] at hm2
    simpa [eq_comm] using hm2
  have hAk_row0 : ∀ (k : Fin 3) (d : Fin 5), redWaveAk (w m 0) k 0 d = 0 := by
    intro k d
    dsimp only [redWaveAk, Matrix.of_apply]
    fin_cases d <;> simp
  ext α β
  dsimp only [gridWaveRHS, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hsum_k :
      (∑ k : Fin 3,
        ∑ d : Fin 5,
          (∑ b : Fin 5, (redWaveA0 (w m 0))⁻¹ 0 b * redWaveAk (w m 0) k b d) *
            gridCenDiff (2 * P_box / (N : ℝ)) k (fun n => w n d α β) m) = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => ?_
    simp_rw [hinv_row0]
    simp [hAk_row0 k d]
  rw [hsum_k, neg_zero, zero_add]
  simp_rw [hinv_row0]
  simp only [Fin.sum_univ_five, redWaveNodeSource5, Matrix.of_apply]
  norm_num

/-- Sample a spacetime metric field `g_bar : Sym2Field4` and its `4` first spacetime partial
derivatives onto `Grid3 N` at initial slice `s₀`. -/
def gridWaveInit (P_box : ℝ) (N : ℕ) (g_bar : Sym2Field4) (s₀ : ℝ) : GridWaveState N :=
  fun m =>
    let z_m : SpacetimePt4 := mkSpacetimePt4 s₀ (gridPoint3 P_box N m)
    fun c => Matrix.of fun α β =>
      if c = 0 then g_bar z_m α β
      else if c = 1 then pderivE4 0 (fun q => g_bar q α β) z_m
      else if hc : 2 ≤ c.val then
        pderivE4 (spatialIdx4 ⟨c.val - 2, by omega⟩) (fun q => g_bar q α β) z_m
      else 0

lemma gridWaveInit_isSymm {P_box : ℝ} {N : ℕ} {g_bar : Sym2Field4}
    (hg_sym : ∀ z : SpacetimePt4, (g_bar z).IsSymm)
    (s₀ : ℝ) (m : Grid3 N) (c : Fin 5) :
    (gridWaveInit P_box N g_bar s₀ m c).IsSymm := by
  ext α β
  dsimp only [Matrix.transpose_apply, gridWaveInit, Matrix.of_apply]
  have hfn : (fun q => g_bar q β α) = (fun q => g_bar q α β) :=
    funext fun q => (hg_sym q).apply α β
  split_ifs with hc0 hc1 hc2
  · exact (hg_sym _).apply α β
  · rw [hfn]
  · rw [hfn]
  · rfl

/-- Universal `ContDiffOn ℝ ⊤` lemma for matrix determinant and matrix inverse of any `Fin d × Fin d`
matrix family on an open subset `Ω` of a normed space `E`. -/
lemma contDiffOn_det_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {Ω : Set E} {M : E → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ a b : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x a b) Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).det) Ω := by
  have hfn : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  classical
  have hprod : ∀ (s : Finset (Fin d)),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, M x (σ i) i) Ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [contDiffOn_const]
    | @insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact (hM (σ i) i).mul ih
  exact hprod Finset.univ

lemma contDiffOn_inv_matrix_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {Ω : Set E} {M : E → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ a b : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x a b) Ω)
    (hdet : ∀ x ∈ Ω, (M x).det ≠ 0) :
    ∀ a b : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x)⁻¹ a b) Ω := by
  intro a b
  have hdet_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).det) Ω := contDiffOn_det_fin hM
  have hadj_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).adjugate a b) Ω := by
    have hfn : (fun x => (M x).adjugate a b) =
        fun x => ((M x).updateRow b (Pi.single a 1)).det :=
      funext fun x => Matrix.adjugate_apply (M x) a b
    rw [hfn]
    refine contDiffOn_det_fin fun i j => ?_
    by_cases hib : i = b
    · simp [Matrix.updateRow_apply, hib, contDiffOn_const]
    · simp [Matrix.updateRow_apply, hib, hM i j]
  have hfn_inv : (fun x => (M x)⁻¹ a b) =
      fun x => ((M x).det)⁻¹ * (M x).adjugate a b := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hfn_inv]
  exact (hdet_cd.inv hdet).mul hadj_cd

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `reducedRicciSymLower4` as a polynomial in its matrix and
vector arguments on any normed space `E`. -/
private lemma contDiffOn_reducedRicciSymLower4_of_entries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
    {G G_inv : E → Matrix (Fin 4) (Fin 4) ℝ}
    {dG : E → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {P_val : E → Fin 4 → ℝ} {dP_val : E → Fin 4 → Fin 4 → ℝ}
    (hG : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G x a b) Ω)
    (hGinv : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G_inv x a b) Ω)
    (hdG : ∀ c a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => dG x c a b) Ω)
    (hP : ∀ lam : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P_val x lam) Ω)
    (hdP : ∀ a lam : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => dP_val x a lam) Ω)
    (α β : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => reducedRicciSymLower4 (G x) (G_inv x) (dG x) (P_val x) (dP_val x) α β) Ω := by
  have hchr : ∀ ρ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => algChristoffel4 (G_inv x) (dG x) ρ a b) Ω := by
    intro ρ a b
    dsimp only [algChristoffel4]
    exact contDiffOn_const.mul (ContDiffOn.sum fun σ _ =>
      (hGinv ρ σ).mul (((hdG a b σ).add (hdG b a σ)).sub (hdG σ a b)))
  have hinvd : ∀ c ρ σ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => algInvDeriv4 (G_inv x) (dG x) c ρ σ) Ω := by
    intro c ρ σ
    dsimp only [algInvDeriv4]
    exact ContDiffOn.neg (ContDiffOn.sum fun τ _ => ContDiffOn.sum fun κ _ =>
      ((hGinv ρ τ).mul (hdG c τ κ)).mul (hGinv κ σ))
  have hchrd1 : ∀ c ρ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => algChristoffelDeriv1 (G_inv x) (dG x) c ρ a b) Ω := by
    intro c ρ a b
    dsimp only [algChristoffelDeriv1]
    exact contDiffOn_const.mul (ContDiffOn.sum fun σ _ =>
      (hinvd c ρ σ).mul (((hdG a b σ).add (hdG b a σ)).sub (hdG σ a b)))
  have hgc : ∀ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => algGaugeCovec4 (G x) (G_inv x) (dG x) (P_val x) ν) Ω := by
    intro ν
    dsimp only [algGaugeCovec4]
    exact (contDiffOn_const.mul (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (hGinv a b).mul (((hdG a b ν).add (hdG b a ν)).sub (hdG ν a b)))).sub
      (ContDiffOn.sum fun lam _ => (hG ν lam).mul (hP lam))
  have hgcd1 : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => algGaugeCovecDeriv1 (G x) (G_inv x) (dG x) (P_val x) (dP_val x) μ ν) Ω := by
    intro μ ν
    dsimp only [algGaugeCovecDeriv1]
    exact (contDiffOn_const.mul (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (hinvd μ a b).mul (((hdG a b ν).add (hdG b a ν)).sub (hdG ν a b)))).sub
      (ContDiffOn.sum fun lam _ => ((hdG μ ν lam).mul (hP lam)).add ((hG ν lam).mul (hdP μ lam)))
  have hraw : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => reducedRicciRawLower4 (G x) (G_inv x) (dG x) (P_val x) (dP_val x) a b) Ω := by
    intro a b
    dsimp only [reducedRicciRawLower4]
    refine ((((ContDiffOn.sum fun μ _ => (hchrd1 μ μ b a).sub (hchrd1 b μ μ a)).add
      (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun κ _ =>
        ((hchr μ μ κ).mul (hchr κ b a)).sub ((hchr μ b κ).mul (hchr κ μ a)))).sub
      (contDiffOn_const.mul ((hgcd1 a b).add (hgcd1 b a)))).add
      (contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        ((hchr ρ a b).add (hchr ρ b a)).mul (hgc ρ))))
  dsimp only [reducedRicciSymLower4]
  exact contDiffOn_const.mul ((hraw α β).add (hraw β α))

/-- Joint `ContDiffOn ℝ ⊤` regularity of `symPart4 (gridWaveRHS ...)` on any subset `Ω` where every
node metric `symPart4 (w m 0)` lies within `1 / 5` of `etaMat4`. -/
private lemma contDiffOn_symPart_gridWaveRHS
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {P_box : ℝ} {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    {Ω : Set E} {decodeS : E → ℝ} {decodeW : E → GridWaveState N}
    (hS_cd : ContDiff ℝ (⊤ : ℕ∞) decodeS)
    (hW_cd : ∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4),
      ContDiff ℝ (⊤ : ℕ∞) (fun X => decodeW X m c α β))
    (hΩ_near : ∀ X ∈ Ω, ∀ m : Grid3 N,
      matL1Norm4 (symPart4 (decodeW X m 0) - etaMat4) ≤ 1 / 5) :
    ∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun X => symPart4 (gridWaveRHS P_box N P (decodeS X) (decodeW X) m c) α β) Ω := by
  have hsymG_cd : ∀ (m : Grid3 N) (a b : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun X : E => symPart4 (decodeW X m 0) a b) Ω := by
    intro m a b
    dsimp only [symPart4, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    exact contDiffOn_const.mul (((hW_cd m 0 a b).add (hW_cd m 0 b a)).contDiffOn)
  have hsymG_inv_cd : ∀ (m : Grid3 N) (a b : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun X : E => (symPart4 (decodeW X m 0))⁻¹ a b) Ω := by
    intro m
    exact contDiffOn_inv_matrix_fin (hsymG_cd m) fun X hX =>
      (near_etaMat4_invertible_and_inv_bound (hΩ_near X hX m)).2.1.ne
  have hA0_cd : ∀ (m : Grid3 N) (a b : Fin 5),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun X : E => redWaveA0 (decodeW X m 0) a b) Ω := by
    intro m a b
    dsimp only [redWaveA0, Matrix.of_apply]
    split_ifs
    · exact contDiffOn_const
    · exact (hsymG_inv_cd m 0 0).neg
    · exact hsymG_inv_cd m _ _
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hA0_inv_cd : ∀ (m : Grid3 N) (a b : Fin 5),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun X : E => (redWaveA0 (decodeW X m 0))⁻¹ a b) Ω := by
    intro m
    exact contDiffOn_inv_matrix_fin (hA0_cd m) fun X hX =>
      (redWaveA0_posDef_and_quad_bounds (hΩ_near X hX m)).2.2.ne_zero
  have hAk_cd : ∀ (m : Grid3 N) (k : Fin 3) (a b : Fin 5),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun X : E => redWaveAk (decodeW X m 0) k a b) Ω := by
    intro m k a b
    dsimp only [redWaveAk, Matrix.of_apply]
    split_ifs
    · exact contDiffOn_const.mul (hsymG_inv_cd m 0 (spatialIdx4 k))
    · exact (hsymG_inv_cd m _ _).neg
    · exact contDiffOn_const
    · exact (hsymG_inv_cd m _ _).neg
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hzm_cd : ∀ m : Grid3 N,
      ContDiff ℝ (⊤ : ℕ∞) (fun X : E => mkSpacetimePt4 (decodeS X) (gridPoint3 P_box N m)) := by
    intro m
    have hfn : (fun X : E => mkSpacetimePt4 (decodeS X) (gridPoint3 P_box N m)) =
        fun X : E => mkSpacetimePt4 0 (gridPoint3 P_box N m) + (decodeS X) • basisE4 0 := by
      funext X; ext μ
      fin_cases μ <;>
        simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
    rw [hfn]
    exact contDiff_const.add (hS_cd.smul contDiff_const)
  have hF_cd : ∀ (m : Grid3 N) (d : Fin 5) (α β : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun X : E =>
          redWaveNodeSource5 P (mkSpacetimePt4 (decodeS X) (gridPoint3 P_box N m))
            (decodeW X m) d α β) Ω := by
    intro m d α β
    dsimp only [redWaveNodeSource5, Matrix.of_apply]
    split_ifs with hd0 hd1
    · dsimp only [symPart4, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      exact contDiffOn_const.mul (((hW_cd m 1 α β).add (hW_cd m 1 β α)).contDiffOn)
    · refine contDiffOn_const.mul (contDiffOn_reducedRicciSymLower4_of_entries
        (hsymG_cd m) (hsymG_inv_cd m) ?_ ?_ ?_ α β)
      · intro c a b
        dsimp only [dGFromNode5]
        split_ifs <;>
          (dsimp only [symPart4, Matrix.smul_apply, Matrix.add_apply,
             Matrix.transpose_apply, smul_eq_mul];
           exact contDiffOn_const.mul (((hW_cd m _ a b).add (hW_cd m _ b a)).contDiffOn))
      · intro lam
        exact ((hP_cd lam).comp (hzm_cd m)).contDiffOn
      · intro a lam
        have hdp : ContDiff ℝ (⊤ : ℕ∞) (pderivE4 a (fun q => P q lam)) := by
          change ContDiff ℝ (⊤ : ℕ∞)
            (fun q => (ContinuousLinearMap.apply ℝ ℝ (basisE4 a)) (fderiv ℝ (fun w => P w lam) q))
          exact (ContinuousLinearMap.apply ℝ ℝ (basisE4 a)).contDiff.comp
            ((hP_cd lam).fderiv_right (by simp))
        exact (hdp.comp (hzm_cd m)).contDiffOn
    · exact contDiffOn_const
  have hRHS_raw_cd : ∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun X : E => gridWaveRHS P_box N P (decodeS X) (decodeW X) m c α β) Ω := by
    intro m c α β
    dsimp only [gridWaveRHS, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      gridCenDiff]
    refine (ContDiffOn.neg (ContDiffOn.sum fun k _ => ContDiffOn.sum fun d _ => ?_)).add
      (ContDiffOn.sum fun d _ => (hA0_inv_cd m c d).mul (hF_cd m d α β))
    refine (ContDiffOn.sum fun b _ => (hA0_inv_cd m c b).mul (hAk_cd m k b d)).mul ?_
    exact (((hW_cd _ d α β).sub (hW_cd _ d α β)).contDiffOn).mul contDiffOn_const
  intro m c α β
  dsimp only [symPart4, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  exact contDiffOn_const.mul ((hRHS_raw_cd m c α β).add (hRHS_raw_cd m c β α))

/-- **Smooth Local-Ball Finite-Grid ODE Solution (`exists_grid_wave_ode_sol_on_ball`)**:
For every mesh cardinality `N ≥ 1` (`[NeZero N]`), period half-width `P_box ∈ ℝ`, globally `C^∞`
prescribed gauge field `P : SpacetimePt4 → Fin 4 → ℝ`, symmetric initial metric field
`g_bar : Sym2Field4`, initial time `s₀ ∈ ℝ`, time radius `T_rad > 0`, and entry cutoff radius
`R_cut > 0`, there exists a smooth curve `w : ℝ → GridWaveState N` such that:
1. `w s₀ = gridWaveInit P_box N g_bar s₀`;
2. Entrywise matrix symmetry `(w s m c).IsSymm` holds for **all** `s ∈ ℝ`, `m : Grid3 N`, `c : Fin 5`;
3. `s ↦ w s m c α β` is `C^∞` (`ContDiff ℝ ⊤`) on all of `ℝ` for every `(m, c, α, β)`;
4. At every time `s ∈ [s₀ - T_rad, s₀ + T_rad]` where
   `(∀ m, matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 10)` and
   `(∀ m c α β, |w s m c α β| ≤ R_cut)`,
   `w` satisfies the exact unmodified discrete PDE system:
   `∀ m c α β, HasDerivAt (fun t => w t m c α β) (gridWaveRHS P_box N P s (w s) m c α β) s`. -/
theorem exists_grid_wave_ode_sol_on_ball {N : ℕ} [NeZero N] (P_box : ℝ)
    {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    {g_bar : Sym2Field4}
    (hg_sym : ∀ z : SpacetimePt4, (g_bar z).IsSymm)
    (s₀ : ℝ) {T_rad R_cut : ℝ} (_hT : 0 < T_rad) (hR : 0 < R_cut) :
    ∃ w : ℝ → GridWaveState N,
      w s₀ = gridWaveInit P_box N g_bar s₀ ∧
      (∀ (s : ℝ) (m : Grid3 N) (c : Fin 5), (w s m c).IsSymm) ∧
      (∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4),
        ContDiff ℝ (⊤ : ℕ∞) (fun s => w s m c α β)) ∧
      (∀ s ∈ Icc (s₀ - T_rad) (s₀ + T_rad),
        (∀ m : Grid3 N, matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 10) →
        (∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4), |w s m c α β| ≤ R_cut) →
        ∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4),
          HasDerivAt (fun t => w t m c α β) (gridWaveRHS P_box N P s (w s) m c α β) s) := by
  classical
  let Idx := Grid3 N × Fin 5 × Fin 4 × Fin 4
  let M_dim : ℕ := Fintype.card Idx
  let e_idx : Idx ≃ Fin M_dim := Fintype.equivFin Idx
  let E := EuclideanSpace ℝ (Fin (M_dim + 1))
  let decodeS : E → ℝ := fun X => X 0
  let decodeW : E → GridWaveState N := fun X m c =>
    Matrix.of fun α β => X (e_idx (m, c, α, β)).succ
  let encodeSW : ℝ → GridWaveState N → E := fun s w =>
    (WithLp.equiv 2 (Fin (M_dim + 1) → ℝ)).symm fun j =>
      Fin.cases s (fun i =>
        let p := e_idx.symm i
        w p.1 p.2.1 p.2.2.1 p.2.2.2) j
  have hdecS_enc : ∀ s w, decodeS (encodeSW s w) = s := fun _ _ => rfl
  have hdecW_enc : ∀ s w, decodeW (encodeSW s w) = w := by
    intro s w; funext m c; ext α β
    dsimp only [decodeW, encodeSW, Matrix.of_apply]
    change Fin.cases s (fun i =>
      let p := e_idx.symm i
      w p.1 p.2.1 p.2.2.1 p.2.2.2) (e_idx (m, c, α, β)).succ = w m c α β
    rw [Fin.cases_succ, Equiv.symm_apply_apply]
  have hcoord_cd : ∀ j : Fin (M_dim + 1), ContDiff ℝ (⊤ : ℕ∞) (fun X : E => X j) :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j : E →L[ℝ] ℝ).contDiff
  let Ω : Set E :=
    {X : E | ∀ m : Grid3 N, matL1Norm4 (symPart4 (decodeW X m 0) - etaMat4) < 1 / 6}
  have hmat_cont : ∀ m : Grid3 N,
      Continuous (fun X : E => matL1Norm4 (symPart4 (decodeW X m 0) - etaMat4)) := by
    intro m
    dsimp only [matL1Norm4]
    refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
    change Continuous (fun X : E =>
      |(1 / 2 : ℝ) * (X (e_idx (m, 0, μ, ν)).succ + X (e_idx (m, 0, ν, μ)).succ) - etaMat4 μ ν|)
    exact ((continuous_const.mul
      ((hcoord_cd (e_idx (m, 0, μ, ν)).succ).continuous.add
       (hcoord_cd (e_idx (m, 0, ν, μ)).succ).continuous)).sub continuous_const).abs
  have hΩ_open : IsOpen Ω := by
    have hΩ_eq : Ω = ⋂ m : Grid3 N,
        {X : E | matL1Norm4 (symPart4 (decodeW X m 0) - etaMat4) < 1 / 6} := by
      ext X; simp [Ω]
    rw [hΩ_eq]
    exact isOpen_iInter_of_finite fun m => isOpen_lt (hmat_cont m) continuous_const
  have hΩ_near : ∀ X ∈ Ω, ∀ m : Grid3 N,
      matL1Norm4 (symPart4 (decodeW X m 0) - etaMat4) ≤ 1 / 5 :=
    fun X hX m => le_trans (hX m).le (by norm_num)
  let K : Set E :=
    {X : E | decodeS X ∈ Icc (s₀ - T_rad) (s₀ + T_rad) ∧
      (∀ m : Grid3 N, matL1Norm4 (symPart4 (decodeW X m 0) - etaMat4) ≤ 1 / 10) ∧
      (∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4), |decodeW X m c α β| ≤ R_cut)}
  have hK_sub_Ω : K ⊆ Ω := fun X hX m => lt_of_le_of_lt (hX.2.1 m) (by norm_num)
  have hK_closed : IsClosed K := by
    have hK_eq : K =
        {X : E | decodeS X ∈ Icc (s₀ - T_rad) (s₀ + T_rad)} ∩
        ((⋂ m : Grid3 N,
          {X : E | matL1Norm4 (symPart4 (decodeW X m 0) - etaMat4) ≤ 1 / 10}) ∩
         (⋂ (m : Grid3 N) (c : Fin 5) (α : Fin 4) (β : Fin 4),
          {X : E | |decodeW X m c α β| ≤ R_cut})) := by
      ext X; simp [K]
    rw [hK_eq]
    refine (isClosed_Icc.preimage (hcoord_cd 0).continuous).inter ?_
    refine (isClosed_iInter fun m => isClosed_le (hmat_cont m) continuous_const).inter ?_
    exact isClosed_iInter fun m => isClosed_iInter fun c =>
      isClosed_iInter fun α => isClosed_iInter fun β =>
        isClosed_le (hcoord_cd (e_idx (m, c, α, β)).succ).continuous.abs continuous_const
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    let B_coord : ℝ := max (|s₀| + T_rad) R_cut
    have hB_nn : 0 ≤ B_coord := le_trans hR.le (le_max_right _ _)
    refine ⟨Real.sqrt (((M_dim + 1 : ℕ) : ℝ) * B_coord ^ 2), fun X hX => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hcoord_le : ∀ j : Fin (M_dim + 1), ‖X j‖ ^ 2 ≤ B_coord ^ 2 := by
      intro j
      rw [Real.norm_eq_abs]
      have habs : |X j| ≤ B_coord := by
        refine Fin.cases ?_ (fun i => ?_) j
        · have hs := hX.1
          dsimp only [decodeS] at hs
          have h1 : |X 0| ≤ |s₀| + T_rad := by
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le s₀, hs.1], by linarith [le_abs_self s₀, hs.2]⟩
          exact le_trans h1 (le_max_left _ _)
        · let p := e_idx.symm i
          have hi : (e_idx p).succ = i.succ := by simp [p]
          rw [← hi]
          exact le_trans (hX.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2) (le_max_right _ _)
      nlinarith [abs_nonneg (X j), hB_nn, habs]
    calc ∑ j : Fin (M_dim + 1), ‖X j‖ ^ 2
        ≤ ∑ _j : Fin (M_dim + 1), B_coord ^ 2 := Finset.sum_le_sum fun j _ => hcoord_le j
      _ = ((M_dim + 1 : ℕ) : ℝ) * B_coord ^ 2 := by simp [Fintype.card_fin]
  have hK_cpt : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩
  obtain ⟨U_eq, K_supp, χ, _hU_open, hK_U, _hU_Ω, hK_supp_cpt, hK_supp_Ω,
    hχ_cd, _hχ_bounds, hχ_one, hχ_zero⟩ :=
    exists_smooth_compact_cutoff_euclidean hK_cpt hΩ_open hK_sub_Ω
  have hRHS_sym_cd := contDiffOn_symPart_gridWaveRHS (P_box := P_box) hP_cd (hcoord_cd 0)
    (fun m c α β => hcoord_cd (e_idx (m, c, α, β)).succ) hΩ_near
  let V_comp : Fin (M_dim + 1) → E → ℝ := fun j =>
    Fin.cases (fun _ => (1 : ℝ))
      (fun i X =>
        if X ∈ Ω then
          let p := e_idx.symm i
          χ X * symPart4 (gridWaveRHS P_box N P (decodeS X) (decodeW X) p.1 p.2.1) p.2.2.1 p.2.2.2
        else 0)
      j
  have hV_comp_cd : ∀ j : Fin (M_dim + 1), ContDiff ℝ (⊤ : ℕ∞) (V_comp j) := by
    intro j
    refine Fin.cases contDiff_const (fun i => ?_) j
    dsimp only [V_comp, Fin.cases_succ]
    let p := e_idx.symm i
    rw [contDiff_iff_contDiffAt]
    intro X
    by_cases hX : X ∈ Ω
    · have hev : (fun Y : E =>
          if Y ∈ Ω then
            χ Y * symPart4 (gridWaveRHS P_box N P (decodeS Y) (decodeW Y) p.1 p.2.1) p.2.2.1 p.2.2.2
          else 0) =ᶠ[nhds X]
          fun Y : E =>
            χ Y * symPart4 (gridWaveRHS P_box N P (decodeS Y) (decodeW Y) p.1 p.2.1) p.2.2.1 p.2.2.2 := by
        filter_upwards [hΩ_open.mem_nhds hX] with Y hY
        simp [hY]
      exact (hχ_cd.contDiffAt.mul
        ((hRHS_sym_cd p.1 p.2.1 p.2.2.1 p.2.2.2).contDiffAt (hΩ_open.mem_nhds hX))).congr_of_eventuallyEq hev
    · have hX_not : X ∈ K_suppᶜ := fun hm => hX (hK_supp_Ω hm)
      have hev : (fun Y : E =>
          if Y ∈ Ω then
            χ Y * symPart4 (gridWaveRHS P_box N P (decodeS Y) (decodeW Y) p.1 p.2.1) p.2.2.1 p.2.2.2
          else 0) =ᶠ[nhds X] fun _ => (0 : ℝ) := by
        filter_upwards [hK_supp_cpt.isClosed.isOpen_compl.mem_nhds hX_not] with Y hY
        have h0 : χ Y = 0 := hχ_zero Y hY
        by_cases hYΩ : Y ∈ Ω <;> simp [hYΩ, h0]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  let V_ext : E → E := fun X =>
    ∑ j : Fin (M_dim + 1), (V_comp j X) • EuclideanSpace.single j (1 : ℝ)
  have hV_ext_apply : ∀ (X : E) (j : Fin (M_dim + 1)), V_ext X j = V_comp j X := by
    intro X j
    dsimp only [V_ext]
    have hsum : (∑ k : Fin (M_dim + 1), (V_comp k X) • (EuclideanSpace.single k (1 : ℝ) : E)) j =
        ∑ k : Fin (M_dim + 1), ((V_comp k X) • (EuclideanSpace.single k (1 : ℝ) : E)) j := by
      change (EuclideanSpace.proj j)
        (∑ k : Fin (M_dim + 1), (V_comp k X) • (EuclideanSpace.single k (1 : ℝ) : E)) = _
      rw [map_sum]; rfl
    rw [hsum]
    have hsingle : ∀ k : Fin (M_dim + 1),
        ((V_comp k X) • (EuclideanSpace.single k (1 : ℝ) : E)) j =
        if j = k then V_comp k X else 0 := by
      intro k
      change V_comp k X * (Pi.single k (1 : ℝ) : Fin (M_dim + 1) → ℝ) j = _
      simp [Pi.single_apply]
    simp_rw [hsingle]
    simp
  have hV_ext_cd : ContDiff ℝ (⊤ : ℕ∞) V_ext :=
    ContDiff.sum fun j _ => (hV_comp_cd j).smul contDiff_const
  have hfderiv_zero_outside : ∀ X ∈ K_suppᶜ, fderiv ℝ V_ext X = 0 := by
    intro X hX
    have hev : V_ext =ᶠ[nhds X] fun _ => (EuclideanSpace.single 0 (1 : ℝ) : E) := by
      filter_upwards [hK_supp_cpt.isClosed.isOpen_compl.mem_nhds hX] with Y hY
      ext j
      rw [hV_ext_apply Y j]
      change V_comp j Y = (Pi.single 0 (1 : ℝ) : Fin (M_dim + 1) → ℝ) j
      rw [Pi.single_apply]
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [V_comp]
      · have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
        have h0 : χ Y = 0 := hχ_zero Y hY
        simp only [hne, ↓reduceIte, V_comp, Fin.cases_succ]
        by_cases hYΩ : Y ∈ Ω <;> simp [hYΩ, h0]
    exact ((hasFDerivAt_const (EuclideanSpace.single 0 (1 : ℝ) : E) X).congr_of_eventuallyEq hev).fderiv
  have hdf_cont : Continuous (fun X : E => ‖fderiv ℝ V_ext X‖) :=
    (hV_ext_cd.continuous_fderiv (by simp)).norm
  obtain ⟨M_lip, hM_lip⟩ := hK_supp_cpt.exists_bound_of_continuousOn hdf_cont.continuousOn
  let K_lip : ℝ := max 0 M_lip
  have hK_lip_bd : ∀ X : E, ‖fderiv ℝ V_ext X‖ ≤ K_lip := by
    intro X
    by_cases hX : X ∈ K_supp
    · have h1 : |‖fderiv ℝ V_ext X‖| ≤ M_lip := by simpa [Real.norm_eq_abs] using hM_lip X hX
      exact le_trans (le_of_abs_le h1) (le_max_right 0 M_lip)
    · rw [hfderiv_zero_outside X hX, norm_zero]
      exact le_max_left 0 M_lip
  obtain ⟨flow, hflow_cd, hflow_zero, hflow_deriv, _hflow_grp⟩ :=
    exists_global_smooth_ode_flow hV_ext_cd (le_max_left 0 M_lip) hK_lip_bd
  let X₀ : E := encodeSW s₀ (gridWaveInit P_box N g_bar s₀)
  let γ : ℝ → E := fun s => flow (s - s₀) X₀
  have hγ_s0 : γ s₀ = X₀ := by dsimp only [γ]; rw [sub_self, hflow_zero]
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ :=
    hflow_cd.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
  have hγ_coord_deriv : ∀ (s : ℝ) (j : Fin (M_dim + 1)),
      HasDerivAt (fun t => γ t j) (V_comp j (γ s)) s := by
    intro s j
    let proj_j : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) j).comp
        (EuclideanSpace.equiv (Fin (M_dim + 1)) ℝ).toContinuousLinearMap
    have hfj : HasDerivAt (fun τ => proj_j (flow τ X₀)) (V_comp j (flow (s - s₀) X₀)) (s - s₀) := by
      have hp := proj_j.hasFDerivAt.comp_hasDerivAt (s - s₀) (hflow_deriv (s - s₀) X₀)
      have hv : proj_j (V_ext (flow (s - s₀) X₀)) = V_comp j (flow (s - s₀) X₀) :=
        hV_ext_apply (flow (s - s₀) X₀) j
      rwa [hv] at hp
    have hcomp := hfj.comp s ((hasDerivAt_id' s).sub_const s₀)
    change HasDerivAt (fun t => γ t j) (V_comp j (γ s) * 1) s at hcomp
    rwa [mul_one] at hcomp
  have hγ_time : ∀ s : ℝ, decodeS (γ s) = s := by
    have hdiff0 : ∀ s : ℝ, HasDerivAt (fun t => γ t 0 - t) 0 s := by
      intro s
      have hd := (hγ_coord_deriv s 0).sub (hasDerivAt_id s)
      dsimp only [V_comp, Fin.cases_zero] at hd
      rwa [sub_self] at hd
    have hconst : ∀ s : ℝ, γ s 0 - s = γ s₀ 0 - s₀ := fun s =>
      is_const_of_deriv_eq_zero
        (fun t => (hdiff0 t).differentiableAt)
        (fun t => (hdiff0 t).deriv) s s₀
    intro s
    have hs0_val : γ s₀ 0 = s₀ := by
      rw [hγ_s0]; exact hdecS_enc s₀ _
    dsimp only [decodeS]
    linarith [hconst s, hs0_val]
  let w : ℝ → GridWaveState N := fun s => decodeW (γ s)
  have hw_s0 : w s₀ = gridWaveInit P_box N g_bar s₀ := by
    dsimp only [w]; rw [hγ_s0, hdecW_enc]
  have hw_sym : ∀ (s : ℝ) (m : Grid3 N) (c : Fin 5), (w s m c).IsSymm := by
    intro s m c; ext α β
    dsimp only [Matrix.transpose_apply]
    have hskew_deriv : ∀ t : ℝ, HasDerivAt (fun τ => w τ m c β α - w τ m c α β) 0 t := by
      intro t
      have hd1 := hγ_coord_deriv t (e_idx (m, c, β, α)).succ
      have hd2 := hγ_coord_deriv t (e_idx (m, c, α, β)).succ
      have heq_v : V_comp (e_idx (m, c, β, α)).succ (γ t) =
          V_comp (e_idx (m, c, α, β)).succ (γ t) := by
        dsimp only [V_comp, Fin.cases_succ]
        simp only [Equiv.symm_apply_apply]
        by_cases hγt : γ t ∈ Ω
        · simp only [hγt, ↓reduceIte]
          rw [(symPart4_isSymm _).apply α β]
        · simp [hγt]
      have hsub := hd1.sub hd2
      rw [heq_v, sub_self] at hsub
      exact hsub
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hskew_deriv t).differentiableAt)
      (fun t => (hskew_deriv t).deriv) s s₀
    have hinit0 : w s₀ m c β α - w s₀ m c α β = 0 := by
      rw [hw_s0, (gridWaveInit_isSymm hg_sym s₀ m c).apply α β, sub_self]
    linarith [hconst, hinit0]
  refine ⟨w, hw_s0, hw_sym, ?_, ?_⟩
  · intro m c α β
    exact (hcoord_cd (e_idx (m, c, α, β)).succ).comp hγ_cd
  · intro s hs hnear_m hcut_m m c α β
    have hmem_K : γ s ∈ K := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hγ_time s]; exact hs
      · intro m'
        change matL1Norm4 (symPart4 (w s m' 0) - etaMat4) ≤ 1 / 10
        rw [symPart4_eq_self (hw_sym s m' 0)]
        exact hnear_m m'
      · intro m' c' α' β'
        exact hcut_m m' c' α' β'
    have hmem_U : γ s ∈ U_eq := hK_U hmem_K
    have hmem_Ω : γ s ∈ Ω := hK_sub_Ω hmem_K
    have hd := hγ_coord_deriv s (e_idx (m, c, α, β)).succ
    have hv_eq : V_comp (e_idx (m, c, α, β)).succ (γ s) =
        gridWaveRHS P_box N P s (w s) m c α β := by
      dsimp only [V_comp, Fin.cases_succ]
      simp only [Equiv.symm_apply_apply, hmem_Ω, ↓reduceIte, hχ_one (γ s) hmem_U, one_mul,
        hγ_time s]
      change symPart4 (gridWaveRHS P_box N P s (w s) m c) α β =
        gridWaveRHS P_box N P s (w s) m c α β
      rw [symPart4_eq_self (gridWaveRHS_isSymm_of_isSymm P s (hw_sym s) m c)]
    rwa [hv_eq] at hd


/-! #### 5B. Discrete `A⁰`-Weighted Sobolev Energy, Tame Coefficient Algebra, and Uniform Lifespan -/

/-- Discrete `A⁰`-weighted Sobolev energy of order `k` on `Grid3 N`:
`E_k(w) = ∑_{|γ| ≤ k} ∑_{μ, ν} h³ ∑_m (Δ^γ w_{·, μν}(m))ᵀ A⁰(w m 0) (Δ^γ w_{·, μν}(m))`. -/
def gridWaveEnergy {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (w : GridWaveState N) : ℝ :=
  ∑ γ ∈ multiIndicesUpTo3 k, ∑ μ : Fin 4, ∑ ν : Fin 4,
    h ^ 3 * ∑ m : Grid3 N,
      let v : Fin 5 → ℝ := fun c => gridIterFwdDiff h γ (fun n => w n c μ ν) m
      dotProduct v ((redWaveA0 (w m 0)).mulVec v)

/-- Unweighted squared discrete `H^k_h` sum `∑_{|γ| ≤ k} ∑_{μ, ν, c} ‖Δ^γ w_{c, μν}‖_{L²_h}²`. -/
def gridWaveSobolevSq {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (w : GridWaveState N) : ℝ :=
  ∑ γ ∈ multiIndicesUpTo3 k, ∑ μ : Fin 4, ∑ ν : Fin 4,
    ∑ c : Fin 5, gridL2Sq h (gridIterFwdDiff h γ (fun n => w n c μ ν))

/-- Total `H^k_h` norm sum `∑_{c, μ, ν} gridSobolevNorm h k (w · c μ ν)` across all 80 state slots. -/
def gridWaveStateSobolevSum {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (w : GridWaveState N) : ℝ :=
  ∑ c : Fin 5, ∑ μ : Fin 4, ∑ ν : Fin 4, gridSobolevNorm h k (fun n => w n c μ ν)

/-- Total `W^{r, ∞}_h` norm sum `∑_{c, μ, ν} gridDiffSupNorm h r (w · c μ ν)` across all 80 slots. -/
def gridWaveStateSupSum {N : ℕ} [NeZero N] (h : ℝ) (r : ℕ) (w : GridWaveState N) : ℝ :=
  ∑ c : Fin 5, ∑ μ : Fin 4, ∑ ν : Fin 4, gridDiffSupNorm h r (fun n => w n c μ ν)

lemma gridWaveSobolevSq_nonneg {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (w : GridWaveState N) :
    0 ≤ gridWaveSobolevSq h k w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridL2Sq_nonneg hh _

lemma gridWaveStateSobolevSum_nonneg {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) (w : GridWaveState N) :
    0 ≤ gridWaveStateSobolevSum h k w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => gridSobolevNorm_nonneg _ _ _

lemma gridWaveStateSupSum_nonneg {N : ℕ} [NeZero N] (h : ℝ) (r : ℕ) (w : GridWaveState N) :
    0 ≤ gridWaveStateSupSum h r w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _

lemma gridWaveStateSupSum_mono {N : ℕ} [NeZero N] (h : ℝ) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (w : GridWaveState N) :
    gridWaveStateSupSum h r₁ w ≤ gridWaveStateSupSum h r₂ w :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => gridDiffSupNorm_mono h hle _

/-- Equivalence `(1 / 2) * gridWaveSobolevSq ≤ gridWaveEnergy ≤ (3 / 2) * gridWaveSobolevSq`
whenever `0 ≤ h` and `∀ m, matL1Norm4 (symPart4 (w m 0) - etaMat4) ≤ 1 / 5`. -/
lemma gridWaveEnergy_equiv_sobolevSq {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    {w : GridWaveState N}
    (hnear : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w m 0) - etaMat4) ≤ 1 / 5) :
    (1 / 2 : ℝ) * gridWaveSobolevSq h k w ≤ gridWaveEnergy h k w ∧
    gridWaveEnergy h k w ≤ (3 / 2 : ℝ) * gridWaveSobolevSq h k w ∧
    0 ≤ gridWaveEnergy h k w := by
  have hterm_eq : ∀ (γ : List (Fin 3)) (μ ν : Fin 4),
      ∑ c : Fin 5, gridL2Sq h (gridIterFwdDiff h γ (fun n => w n c μ ν)) =
        h ^ 3 * ∑ m : Grid3 N,
          ∑ c : Fin 5, (gridIterFwdDiff h γ (fun n => w n c μ ν) m) ^ 2 := by
    intro γ μ ν
    dsimp only [gridL2Sq]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hlo : (1 / 2 : ℝ) * gridWaveSobolevSq h k w ≤ gridWaveEnergy h k w := by
    dsimp only [gridWaveSobolevSq, gridWaveEnergy]
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun μ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ν _ => ?_
    rw [hterm_eq γ μ ν, ← mul_assoc, mul_comm (1 / 2 : ℝ) (h ^ 3), mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (pow_nonneg hh 3)
    exact ((redWaveA0_posDef_and_quad_bounds (hnear m)).1 _).1
  have hhi : gridWaveEnergy h k w ≤ (3 / 2 : ℝ) * gridWaveSobolevSq h k w := by
    dsimp only [gridWaveSobolevSq, gridWaveEnergy]
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun μ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ν _ => ?_
    rw [hterm_eq γ μ ν]
    have hrw : (3 / 2 : ℝ) * (h ^ 3 * ∑ m : Grid3 N,
        ∑ c : Fin 5, (gridIterFwdDiff h γ (fun n => w n c μ ν) m) ^ 2) =
        h ^ 3 * ∑ m : Grid3 N,
          ((3 / 2 : ℝ) * ∑ c : Fin 5, (gridIterFwdDiff h γ (fun n => w n c μ ν) m) ^ 2) := by
      rw [← Finset.mul_sum]; ring
    rw [hrw]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (pow_nonneg hh 3)
    exact ((redWaveA0_posDef_and_quad_bounds (hnear m)).1 _).2
  exact ⟨hlo, hhi, le_trans (mul_nonneg (by norm_num) (gridWaveSobolevSq_nonneg hh k w)) hlo⟩

lemma gridWaveEnergy_mono {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {w : GridWaveState N}
    (hnear : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w m 0) - etaMat4) ≤ 1 / 5) :
    gridWaveEnergy h k₁ w ≤ gridWaveEnergy h k₂ w := by
  dsimp only [gridWaveEnergy]
  refine Finset.sum_le_sum_of_subset_of_nonneg (multiIndicesUpTo3_mono hle) fun γ _ _ => ?_
  refine Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_
  refine mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun m _ => ?_)
  exact le_trans (by positivity) (((redWaveA0_posDef_and_quad_bounds (hnear m)).1 _).1)

/-- Mutual comparison between `gridWaveEnergy h k w` and `gridWaveStateSobolevSum h k w`. -/
lemma gridWaveStateSobolevSum_bounds_of_energy {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (k : ℕ) {w : GridWaveState N}
    (hnear : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w m 0) - etaMat4) ≤ 1 / 5) :
    let K_card : ℝ := ((multiIndicesUpTo3 k).card : ℝ)
    gridWaveEnergy h k w ≤ 120 * K_card * (gridWaveStateSobolevSum h k w) ^ 2 ∧
    gridWaveStateSobolevSum h k w ≤
      80 * Real.sqrt (2 * K_card * gridWaveEnergy h k w) ∧
    (gridWaveStateSobolevSum h k w) ^ 2 ≤
      12800 * K_card * gridWaveEnergy h k w := by
  intro K_card
  obtain ⟨hlo, hhi, hE_nn⟩ := gridWaveEnergy_equiv_sobolevSq hh k hnear
  let W : ℝ := gridWaveStateSobolevSum h k w
  have hW_nn : 0 ≤ W := gridWaveStateSobolevSum_nonneg h k w
  have hK_nn : 0 ≤ K_card := Nat.cast_nonneg _
  -- 1. Upper bound on `gridWaveEnergy`: every term `gridL2Sq h (Δ^γ w_{c, μν}) ≤ W²`.
  have hE_le : gridWaveEnergy h k w ≤ 120 * K_card * W ^ 2 := by
    have hterm : ∀ γ ∈ multiIndicesUpTo3 k, ∀ (μ ν : Fin 4) (c : Fin 5),
        gridL2Sq h (gridIterFwdDiff h γ (fun n => w n c μ ν)) ≤ W ^ 2 := by
      intro γ hγ μ ν c
      have h1 : gridL2Norm h (gridIterFwdDiff h γ (fun n => w n c μ ν)) ≤
          gridSobolevNorm h k (fun n => w n c μ ν) := by
        dsimp only [gridSobolevNorm]
        exact Finset.single_le_sum
          (f := fun β => gridL2Norm h (gridIterFwdDiff h β (fun n => w n c μ ν)))
          (fun _ _ => gridL2Norm_nonneg h _) hγ
      have h2 : gridSobolevNorm h k (fun n => w n c μ ν) ≤ W := by
        have htri : ∀ (F : Fin 5 → Fin 4 → Fin 4 → ℝ),
            (∀ a b d, 0 ≤ F a b d) → F c μ ν ≤ ∑ a : Fin 5, ∑ b : Fin 4, ∑ d : Fin 4, F a b d := by
          intro F hF
          refine le_trans (Finset.single_le_sum (f := fun d => F c μ d) (fun d _ => hF c μ d)
            (Finset.mem_univ ν)) ?_
          refine le_trans (Finset.single_le_sum (f := fun b => ∑ d, F c b d)
            (fun b _ => Finset.sum_nonneg fun d _ => hF c b d) (Finset.mem_univ μ)) ?_
          exact Finset.single_le_sum (f := fun a => ∑ b, ∑ d, F a b d)
            (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => hF a b d)
            (Finset.mem_univ c)
        exact htri (fun a b d => gridSobolevNorm h k (fun n => w n a b d))
          (fun _ _ _ => gridSobolevNorm_nonneg _ _ _)
      have h3 : gridL2Norm h (gridIterFwdDiff h γ (fun n => w n c μ ν)) ≤ W := le_trans h1 h2
      have hsq : (gridL2Norm h (gridIterFwdDiff h γ (fun n => w n c μ ν))) ^ 2 =
          gridL2Sq h (gridIterFwdDiff h γ (fun n => w n c μ ν)) :=
        Real.sq_sqrt (gridL2Sq_nonneg hh _)
      nlinarith [gridL2Norm_nonneg h (gridIterFwdDiff h γ (fun n => w n c μ ν)), hW_nn, h3, hsq]
    have hsob_sq_le : gridWaveSobolevSq h k w ≤ 80 * K_card * W ^ 2 := by
      calc gridWaveSobolevSq h k w
          ≤ ∑ _γ ∈ multiIndicesUpTo3 k, ∑ _μ : Fin 4, ∑ _ν : Fin 4, ∑ _c : Fin 5, W ^ 2 :=
            Finset.sum_le_sum fun γ hγ => Finset.sum_le_sum fun μ _ =>
              Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun c _ => hterm γ hγ μ ν c
        _ = 80 * K_card * W ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K_card]
            ring
    linarith [hhi, hsob_sq_le]
  -- 2. Upper bound on `W`: for each `(c, μ, ν)` and `γ ∈ multiIndicesUpTo3 k`,
  -- `gridL2Norm h (Δ^γ w_{c, μν}) ≤ √(2 * E_k(w))`? Wait: even simpler!
  -- `gridL2Sq h (Δ^γ w_{c, μν}) ≤ gridWaveSobolevSq h k w ≤ 2 * E_k(w)`, AND by Cauchy-Schwarz on `γ`:
  -- `∑_γ gridL2Sq h (Δ^γ w_{c, μν}) ≤ gridWaveSobolevSq h k w ≤ 2 * E_k(w)`, so `gridSobolevNorm ≤ √(K_card * 2 * E_k(w))`!
  have hcomp_le : ∀ (c : Fin 5) (μ ν : Fin 4),
      gridSobolevNorm h k (fun n => w n c μ ν) ≤
        Real.sqrt (2 * K_card * gridWaveEnergy h k w) := by
    intro c μ ν
    have hsum_sq :
        ∑ γ ∈ multiIndicesUpTo3 k,
          gridL2Sq h (gridIterFwdDiff h γ (fun n => w n c μ ν)) ≤
        2 * gridWaveEnergy h k w := by
      have h1 : ∑ γ ∈ multiIndicesUpTo3 k,
          gridL2Sq h (gridIterFwdDiff h γ (fun n => w n c μ ν)) ≤ gridWaveSobolevSq h k w := by
        dsimp only [gridWaveSobolevSq]
        refine Finset.sum_le_sum fun γ _ => ?_
        have htri : ∀ (F : Fin 4 → Fin 4 → Fin 5 → ℝ),
            (∀ a b d, 0 ≤ F a b d) → F μ ν c ≤ ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 5, F a b d := by
          intro F hF
          refine le_trans (Finset.single_le_sum (f := fun d => F μ ν d) (fun d _ => hF μ ν d)
            (Finset.mem_univ c)) ?_
          refine le_trans (Finset.single_le_sum (f := fun b => ∑ d, F μ b d)
            (fun b _ => Finset.sum_nonneg fun d _ => hF μ b d) (Finset.mem_univ ν)) ?_
          exact Finset.single_le_sum (f := fun a => ∑ b, ∑ d, F a b d)
            (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => hF a b d)
            (Finset.mem_univ μ)
        exact htri (fun a b d => gridL2Sq h (gridIterFwdDiff h γ (fun n => w n d a b)))
          (fun _ _ _ => gridL2Sq_nonneg hh _)
      linarith [h1, hlo]
    -- Finite Cauchy–Schwarz `(∑_{γ ∈ S} a_γ)² ≤ S.card * ∑_{γ ∈ S} a_γ²`:
    have hcs_sq : (gridSobolevNorm h k (fun n => w n c μ ν)) ^ 2 ≤
        K_card * ∑ γ ∈ multiIndicesUpTo3 k,
          gridL2Sq h (gridIterFwdDiff h γ (fun n => w n c μ ν)) := by
      dsimp only [gridSobolevNorm, K_card]
      have hgen : ∀ (S : Finset (List (Fin 3))) (f : List (Fin 3) → ℝ),
          (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
        intro S f
        have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
        simpa using h
      refine le_trans (hgen (multiIndicesUpTo3 k) _) (le_of_eq ?_)
      congr 1
      exact Finset.sum_congr rfl fun γ _ => Real.sq_sqrt (gridL2Sq_nonneg hh _)
    have hsq_le : (gridSobolevNorm h k (fun n => w n c μ ν)) ^ 2 ≤
        2 * K_card * gridWaveEnergy h k w := by
      calc (gridSobolevNorm h k (fun n => w n c μ ν)) ^ 2
          ≤ K_card * ∑ γ ∈ multiIndicesUpTo3 k,
              gridL2Sq h (gridIterFwdDiff h γ (fun n => w n c μ ν)) := hcs_sq
        _ ≤ K_card * (2 * gridWaveEnergy h k w) := mul_le_mul_of_nonneg_left hsum_sq hK_nn
        _ = 2 * K_card * gridWaveEnergy h k w := by ring
    rw [← Real.sqrt_sq (gridSobolevNorm_nonneg h k (fun n => w n c μ ν))]
    exact Real.sqrt_le_sqrt hsq_le
  have hW_le : W ≤ 80 * Real.sqrt (2 * K_card * gridWaveEnergy h k w) := by
    calc W ≤ ∑ _c : Fin 5, ∑ _μ : Fin 4, ∑ _ν : Fin 4,
            Real.sqrt (2 * K_card * gridWaveEnergy h k w) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun μ _ =>
            Finset.sum_le_sum fun ν _ => hcomp_le c μ ν
      _ = 80 * Real.sqrt (2 * K_card * gridWaveEnergy h k w) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hW_sq_le : W ^ 2 ≤ 12800 * K_card * gridWaveEnergy h k w := by
    have h1 : W ^ 2 ≤ (80 * Real.sqrt (2 * K_card * gridWaveEnergy h k w)) ^ 2 := by
      nlinarith [hW_nn, hW_le]
    have h2 : (80 * Real.sqrt (2 * K_card * gridWaveEnergy h k w)) ^ 2 =
        6400 * (Real.sqrt (2 * K_card * gridWaveEnergy h k w)) ^ 2 := by ring
    rw [h2, Real.sq_sqrt (by positivity)] at h1
    linarith [h1]
  exact ⟨hE_le, hW_le, hW_sq_le⟩

/-- Explicit mesh-independent `W^{r, ∞}_h` state embedding constant from `E_k` (`r + 3 ≤ k`). -/
def stateSupFromEnergyConst (P_box : ℝ) (r k : ℕ) : ℝ :=
  let L : ℝ := 2 * P_box
  let C_sob_r : ℝ := 8 * ((multiIndicesUpTo3 r).card : ℝ) * (L ^ ((3 : ℝ) / 2) * (1 + L⁻¹) ^ 3)
  80 * C_sob_r * Real.sqrt (2 * ((multiIndicesUpTo3 k).card : ℝ) + 1)

lemma stateSupFromEnergyConst_pos {P_box : ℝ} (hP : 0 < P_box) (r k : ℕ) :
    0 < stateSupFromEnergyConst P_box r k := by
  dsimp only [stateSupFromEnergyConst]
  have hcard : (0 : ℝ) < ((multiIndicesUpTo3 r).card : ℝ) := by
    have hmem : ([] : List (Fin 3)) ∈ multiIndicesUpTo3 r :=
      mem_multiIndicesUpTo3_iff.mpr (Nat.zero_le r)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨[], hmem⟩)
  have hsqrt : 0 < Real.sqrt (2 * ((multiIndicesUpTo3 k).card : ℝ) + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Whenever `r + 3 ≤ k`, `gridWaveStateSupSum h r w ≤ stateSupFromEnergyConst P_box r k * √(1 + E_k(w))`. -/
lemma gridWaveStateSupSum_le_of_energy {N : ℕ} [NeZero N] {P_box : ℝ} (hP : 0 < P_box)
    {r k : ℕ} (hrk : r + 3 ≤ k) {w : GridWaveState N}
    (hnear : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w m 0) - etaMat4) ≤ 1 / 5) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    gridWaveStateSupSum h r w ≤
      stateSupFromEnergyConst P_box r k * Real.sqrt (1 + gridWaveEnergy h k w) := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  obtain ⟨_, hW_le, _⟩ := gridWaveStateSobolevSum_bounds_of_energy hh_pos.le k hnear
  obtain ⟨_, _, hE_nn⟩ := gridWaveEnergy_equiv_sobolevSq hh_pos.le k hnear
  let L : ℝ := 2 * P_box
  let C_sob_r : ℝ := 8 * ((multiIndicesUpTo3 r).card : ℝ) * (L ^ ((3 : ℝ) / 2) * (1 + L⁻¹) ^ 3)
  have hC_nn : 0 ≤ C_sob_r := by dsimp only [C_sob_r, L]; positivity
  calc gridWaveStateSupSum h r w
      ≤ ∑ c : Fin 5, ∑ μ : Fin 4, ∑ ν : Fin 4,
          C_sob_r * gridSobolevNorm h (r + 3) (fun n => w n c μ ν) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun μ _ =>
          Finset.sum_le_sum fun ν _ => gridDiffSupNorm_le_sobolev3 hP r _
    _ ≤ ∑ c : Fin 5, ∑ μ : Fin 4, ∑ ν : Fin 4,
          C_sob_r * gridSobolevNorm h k (fun n => w n c μ ν) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun μ _ =>
          Finset.sum_le_sum fun ν _ =>
            mul_le_mul_of_nonneg_left (gridSobolevNorm_mono h hrk _) hC_nn
    _ = C_sob_r * gridWaveStateSobolevSum h k w := by
        dsimp only [gridWaveStateSobolevSum]; simp_rw [← Finset.mul_sum]
    _ ≤ C_sob_r * (80 * Real.sqrt (2 * ((multiIndicesUpTo3 k).card : ℝ) * gridWaveEnergy h k w)) :=
        mul_le_mul_of_nonneg_left hW_le hC_nn
    _ ≤ stateSupFromEnergyConst P_box r k * Real.sqrt (1 + gridWaveEnergy h k w) := by
        have hsqrt_le :
            Real.sqrt (2 * ((multiIndicesUpTo3 k).card : ℝ) * gridWaveEnergy h k w) ≤
            Real.sqrt (2 * ((multiIndicesUpTo3 k).card : ℝ) + 1) *
              Real.sqrt (1 + gridWaveEnergy h k w) := by
          rw [← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          have hK_nn : (0 : ℝ) ≤ ((multiIndicesUpTo3 k).card : ℝ) := Nat.cast_nonneg _
          nlinarith [hE_nn, hK_nn]
        have hm := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 80 * C_sob_r)
        dsimp only [stateSupFromEnergyConst, C_sob_r, L] at hm ⊢
        linarith [hm]

/-- Miniature tame `(W^{⌊(k+1)/2⌋, ∞}_h, H^k_h)` closure predicate on `Grid3 N`:
`‖f‖_{W^{⌊(k+1)/2⌋, ∞}_h} ≤ M_sup` and `‖f‖_{H^k_h} ≤ M_h2 * (1 + W)`. -/
structure TameGridBound {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ)
    (W : ℝ) (f : Grid3 N → ℝ) (M_sup M_h2 : ℝ) : Prop where
  sup_nn : 0 ≤ M_sup
  h2_nn : 0 ≤ M_h2
  sup_le : gridDiffSupNorm h ((k + 1) / 2) f ≤ M_sup
  h2_le : gridSobolevNorm h k f ≤ M_h2 * (1 + W)

lemma TameGridBound.zero {N : ℕ} [NeZero N] (h : ℝ) (k : ℕ) {W : ℝ} (_hW : 0 ≤ W) :
    TameGridBound h k W (fun _ : Grid3 N => (0 : ℝ)) 0 0 := by
  have h0_iter : ∀ α : List (Fin 3), gridIterFwdDiff h α (fun _ : Grid3 N => (0 : ℝ)) = fun _ => 0 := by
    intro α; induction α with
    | nil => rfl
    | cons i α ih => dsimp only [gridIterFwdDiff]; rw [ih]; funext m; simp [gridFwdDiff]
  refine ⟨le_rfl, le_rfl, ?_, ?_⟩
  · dsimp only [gridDiffSupNorm]
    refine le_of_eq (Finset.sum_eq_zero fun α _ => ?_)
    rw [h0_iter α]
    exact le_antisymm (gridSupNorm_le_iff.mpr fun _ => by simp) (gridSupNorm_nonneg _)
  · rw [zero_mul]
    dsimp only [gridSobolevNorm]
    refine le_of_eq (Finset.sum_eq_zero fun α _ => ?_)
    rw [h0_iter α]; dsimp only [gridL2Norm, gridL2Sq]; simp

lemma TameGridBound.const {N : ℕ} [NeZero N] {P_box : ℝ} (hP : 0 < P_box)
    (k : ℕ) {W : ℝ} (hW : 0 ≤ W) (c : ℝ) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    TameGridBound h k W (fun _ : Grid3 N => c) (|c|) ((2 * P_box) ^ ((3 : ℝ) / 2) * |c|) := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hc_iter : ∀ α : List (Fin 3),
      gridIterFwdDiff h α (fun _ : Grid3 N => c) =
        if α = [] then (fun _ => c) else (fun _ => 0) := by
    intro α; cases α with
    | nil => simp [gridIterFwdDiff]
    | cons i β =>
        simp only [ reduceCtorEq, ↓reduceIte]
        have h1 : gridFwdDiff h i (fun _ : Grid3 N => c) = fun _ => 0 := by
          funext m; simp [gridFwdDiff]
        have h0_all : ∀ γ : List (Fin 3),
            gridIterFwdDiff h γ (fun _ : Grid3 N => (0 : ℝ)) = fun _ => 0 := by
          intro γ; induction γ with
          | nil => rfl
          | cons j γ ih => dsimp only [gridIterFwdDiff]; rw [ih]; funext m; simp [gridFwdDiff]
        change gridFwdDiff h i (gridIterFwdDiff h β (fun _ : Grid3 N => c)) = _
        rw [gridFwdDiff_iterFwdDiff_comm, h1, h0_all β]
  have hnil_mem : ∀ r : ℕ, ([] : List (Fin 3)) ∈ multiIndicesUpTo3 r :=
    fun r => mem_multiIndicesUpTo3_iff.mpr (Nat.zero_le r)
  refine ⟨abs_nonneg c, by positivity, ?_, ?_⟩
  · dsimp only [gridDiffSupNorm]
    have hsum : ∑ α ∈ multiIndicesUpTo3 ((k + 1) / 2),
        gridSupNorm (gridIterFwdDiff h α (fun _ : Grid3 N => c)) =
        gridSupNorm (fun _ : Grid3 N => c) := by
      simp_rw [hc_iter]
      have h0s : gridSupNorm (fun _ : Grid3 N => (0 : ℝ)) = 0 :=
        le_antisymm (gridSupNorm_le_iff.mpr fun _ => by simp) (gridSupNorm_nonneg _)
      calc ∑ α ∈ multiIndicesUpTo3 ((k + 1) / 2),
              gridSupNorm (if α = [] then (fun _ : Grid3 N => c) else (fun _ => 0))
          = ∑ α ∈ multiIndicesUpTo3 ((k + 1) / 2),
              if α = [] then gridSupNorm (fun _ : Grid3 N => c) else 0 :=
            Finset.sum_congr rfl fun α _ => by split_ifs <;> simp [h0s]
        _ = gridSupNorm (fun _ : Grid3 N => c) := by simp [hnil_mem]
    rw [hsum]
    exact gridSupNorm_le_iff.mpr fun _ => le_rfl
  · dsimp only [gridSobolevNorm]
    have hsum : ∑ α ∈ multiIndicesUpTo3 k,
        gridL2Norm h (gridIterFwdDiff h α (fun _ : Grid3 N => c)) =
        gridL2Norm h (fun _ : Grid3 N => c) := by
      simp_rw [hc_iter]
      have h0l : gridL2Norm h (fun _ : Grid3 N => (0 : ℝ)) = 0 := by
        dsimp only [gridL2Norm, gridL2Sq]; simp
      calc ∑ α ∈ multiIndicesUpTo3 k,
              gridL2Norm h (if α = [] then (fun _ : Grid3 N => c) else (fun _ => 0))
          = ∑ α ∈ multiIndicesUpTo3 k,
              if α = [] then gridL2Norm h (fun _ : Grid3 N => c) else 0 :=
            Finset.sum_congr rfl fun α _ => by split_ifs <;> simp [h0l]
        _ = gridL2Norm h (fun _ : Grid3 N => c) := by simp [hnil_mem]
    rw [hsum]
    have hl2 : gridL2Norm h (fun _ : Grid3 N => c) = (2 * P_box) ^ ((3 : ℝ) / 2) * |c| := by
      dsimp only [gridL2Norm, gridL2Sq]
      simp only [Finset.sum_const, Finset.card_univ, gridCard_eq, nsmul_eq_mul]
      have hvol : h ^ 3 * (((N ^ 3 : ℕ) : ℝ) * c ^ 2) = (2 * P_box) ^ 3 * |c| ^ 2 := by
        rw [sq_abs]; push_cast; dsimp only [h]; field_simp [hN_pos.ne']
      rw [hvol, Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg c),
        Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * P_box) 3,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hl2]
    have hK_nn : 0 ≤ (2 * P_box) ^ ((3 : ℝ) / 2) * |c| := by positivity
    nlinarith [hW, hK_nn]

lemma TameGridBound.add {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) {k : ℕ} {W : ℝ}
    {f₁ f₂ : Grid3 N → ℝ} {M₁ H₁ M₂ H₂ : ℝ}
    (h₁ : TameGridBound h k W f₁ M₁ H₁) (h₂ : TameGridBound h k W f₂ M₂ H₂) :
    TameGridBound h k W (fun m => f₁ m + f₂ m) (M₁ + M₂) (H₁ + H₂) := by
  refine ⟨add_nonneg h₁.sup_nn h₂.sup_nn, add_nonneg h₁.h2_nn h₂.h2_nn, ?_, ?_⟩
  · exact le_trans (gridDiffSupNorm_add_le h _ f₁ f₂) (add_le_add h₁.sup_le h₂.sup_le)
  · calc gridSobolevNorm h k (fun m => f₁ m + f₂ m)
        ≤ gridSobolevNorm h k f₁ + gridSobolevNorm h k f₂ := gridSobolevNorm_add_le hh k f₁ f₂
      _ ≤ H₁ * (1 + W) + H₂ * (1 + W) := add_le_add h₁.h2_le h₂.h2_le
      _ = (H₁ + H₂) * (1 + W) := by ring

lemma TameGridBound.neg {N : ℕ} [NeZero N] {h : ℝ} {k : ℕ} {W : ℝ}
    {f : Grid3 N → ℝ} {M H : ℝ} (hf : TameGridBound h k W f M H) :
    TameGridBound h k W (fun m => - f m) M H := by
  refine ⟨hf.sup_nn, hf.h2_nn, ?_, ?_⟩
  · rw [gridDiffSupNorm_neg]; exact hf.sup_le
  · rw [gridSobolevNorm_neg]; exact hf.h2_le

lemma TameGridBound.sub {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) {k : ℕ} {W : ℝ}
    {f₁ f₂ : Grid3 N → ℝ} {M₁ H₁ M₂ H₂ : ℝ}
    (h₁ : TameGridBound h k W f₁ M₁ H₁) (h₂ : TameGridBound h k W f₂ M₂ H₂) :
    TameGridBound h k W (fun m => f₁ m - f₂ m) (M₁ + M₂) (H₁ + H₂) := by
  have hfn : (fun m => f₁ m - f₂ m) = fun m => f₁ m + (- f₂ m) := funext fun _ => sub_eq_add_neg _ _
  rw [hfn]
  exact h₁.add hh h₂.neg

lemma TameGridBound.const_mul {N : ℕ} [NeZero N] {h : ℝ} (_hh : 0 ≤ h) {k : ℕ} {W : ℝ}
    (c : ℝ) {f : Grid3 N → ℝ} {M H : ℝ} (hf : TameGridBound h k W f M H) :
    TameGridBound h k W (fun m => c * f m) (|c| * M) (|c| * H) := by
  refine ⟨mul_nonneg (abs_nonneg c) hf.sup_nn, mul_nonneg (abs_nonneg c) hf.h2_nn, ?_, ?_⟩
  · have hcs : gridDiffSupNorm h ((k + 1) / 2) (fun m => c * f m) =
        |c| * gridDiffSupNorm h ((k + 1) / 2) f := by
      dsimp only [gridDiffSupNorm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [gridIterFwdDiff_const_mul]
      by_cases hc : c = 0
      · subst hc
        simp only [zero_mul, abs_zero]
        exact le_antisymm (gridSupNorm_le_iff.mpr fun _ => by simp) (gridSupNorm_nonneg _)
      · refine le_antisymm (gridSupNorm_le_iff.mpr fun m => ?_) ?_
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le_gridSupNorm _ m) (abs_nonneg c)
        · have hpos : 0 < |c| := abs_pos.mpr hc
          rw [← le_div_iff₀' hpos]
          refine gridSupNorm_le_iff.mpr fun m => ?_
          have hm := abs_le_gridSupNorm (fun n => c * gridIterFwdDiff h α f n) m
          rw [abs_mul] at hm
          exact (le_div_iff₀' hpos).mpr hm
    rw [hcs]
    exact mul_le_mul_of_nonneg_left hf.sup_le (abs_nonneg c)
  · have hcl : gridSobolevNorm h k (fun m => c * f m) = |c| * gridSobolevNorm h k f := by
      dsimp only [gridSobolevNorm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [gridIterFwdDiff_const_mul]
      dsimp only [gridL2Norm, gridL2Sq]
      have hsq : h ^ 3 * (∑ m : Grid3 N, (c * gridIterFwdDiff h α f m) ^ 2) =
          |c| ^ 2 * (h ^ 3 * ∑ m : Grid3 N, (gridIterFwdDiff h α f m) ^ 2) := by
        rw [sq_abs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg c)]
    rw [hcl, mul_assoc]
    exact mul_le_mul_of_nonneg_left hf.h2_le (abs_nonneg c)

lemma TameGridBound.finset_sum {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    {h : ℝ} (hh : 0 ≤ h) {k : ℕ} {W : ℝ} (hW : 0 ≤ W)
    {f : ι → Grid3 N → ℝ} {M H : ι → ℝ}
    (hf : ∀ a ∈ s, TameGridBound h k W (f a) (M a) (H a)) :
    TameGridBound h k W (fun m => ∑ a ∈ s, f a m) (∑ a ∈ s, M a) (∑ a ∈ s, H a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact TameGridBound.zero h k hW
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hh
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma TameGridBound.mul {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) {k : ℕ}
    {f₁ f₂ : Grid3 N → ℝ} {W M₁ H₁ M₂ H₂ : ℝ}
    (h₁ : TameGridBound h k W f₁ M₁ H₁) (h₂ : TameGridBound h k W f₂ M₂ H₂) :
    let C_sup : ℝ := ((multiIndicesUpTo3 ((k + 1) / 2)).card : ℝ) * (2 : ℝ) ^ ((k + 1) / 2)
    let C_tame : ℝ := ((multiIndicesUpTo3 k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k
    TameGridBound h k W (fun m => f₁ m * f₂ m)
      (C_sup * M₁ * M₂) (C_tame * (M₁ * H₂ + H₁ * M₂)) := by
  intro C_sup C_tame
  have hCsup_nn : 0 ≤ C_sup := by dsimp only [C_sup]; positivity
  have hCtame_nn : 0 ≤ C_tame := by dsimp only [C_tame]; positivity
  refine ⟨mul_nonneg (mul_nonneg hCsup_nn h₁.sup_nn) h₂.sup_nn,
    mul_nonneg hCtame_nn (add_nonneg (mul_nonneg h₁.sup_nn h₂.h2_nn)
      (mul_nonneg h₁.h2_nn h₂.sup_nn)), ?_, ?_⟩
  · calc gridDiffSupNorm h ((k + 1) / 2) (fun m => f₁ m * f₂ m)
        ≤ C_sup * gridDiffSupNorm h ((k + 1) / 2) f₁ * gridDiffSupNorm h ((k + 1) / 2) f₂ :=
          gridDiffSupNorm_mul_le hh.ne' ((k + 1) / 2) f₁ f₂
      _ ≤ C_sup * M₁ * M₂ := by
          have hm1 : C_sup * gridDiffSupNorm h ((k + 1) / 2) f₁ ≤ C_sup * M₁ :=
            mul_le_mul_of_nonneg_left h₁.sup_le hCsup_nn
          exact mul_le_mul hm1 h₂.sup_le (gridDiffSupNorm_nonneg _ _ _)
            (mul_nonneg hCsup_nn h₁.sup_nn)
  · have hk_le : k / 2 ≤ (k + 1) / 2 := Nat.div_le_div_right (Nat.le_succ k)
    have hs1 : gridDiffSupNorm h (k / 2) f₁ ≤ M₁ :=
      le_trans (gridDiffSupNorm_mono h hk_le f₁) h₁.sup_le
    have hs2 : gridDiffSupNorm h (k / 2) f₂ ≤ M₂ :=
      le_trans (gridDiffSupNorm_mono h hk_le f₂) h₂.sup_le
    calc gridSobolevNorm h k (fun m => f₁ m * f₂ m)
        ≤ C_tame *
            (gridDiffSupNorm h (k / 2) f₁ * gridSobolevNorm h k f₂ +
             gridSobolevNorm h k f₁ * gridDiffSupNorm h (k / 2) f₂) :=
          gridSobolevNorm_mul_tame hh k f₁ f₂
      _ ≤ C_tame * (M₁ * (H₂ * (1 + W)) + (H₁ * (1 + W)) * M₂) :=
          mul_le_mul_of_nonneg_left
            (add_le_add
              (mul_le_mul hs1 h₂.h2_le (gridSobolevNorm_nonneg _ _ _) h₁.sup_nn)
              (mul_le_mul h₁.h2_le hs2 (gridDiffSupNorm_nonneg _ _ _)
                (le_trans (gridSobolevNorm_nonneg _ _ _) h₁.h2_le)))
            hCtame_nn
      _ = C_tame * (M₁ * H₂ + H₁ * M₂) * (1 + W) := by ring

/-- Uniform mesh-independent sampling bound on `[-T, T] × ℝ³` for any globally `C^∞`
`(2 * P_box)`-spatially periodic spacetime scalar `F : SpacetimePt4 → ℝ`. -/
lemma exists_uniform_periodic_slab_sample_bound {P_box : ℝ} (hP : 0 < P_box)
    {F : SpacetimePt4 → ℝ} (hF_cd : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_per : ∀ (z : SpacetimePt4) (i : Fin 3),
      F (z + (2 * P_box) • basisE4 (spatialIdx4 i)) = F z)
    (T : ℝ) (k : ℕ) :
    ∃ B_F : ℝ, 0 ≤ B_F ∧
      ∀ (N : ℕ) [NeZero N], ∀ s ∈ Icc (-T) T,
        let h : ℝ := 2 * P_box / (N : ℝ)
        let u_s : Grid3 N → ℝ := gridSample3 P_box N (fun x => F (mkSpacetimePt4 s x))
        gridDiffSupNorm h k u_s ≤ B_F ∧
        gridSobolevNorm h k u_s ≤ (2 * P_box) ^ ((3 : ℝ) / 2) * B_F := by
  -- For every spatial multi-index `α : List (Fin 3)`, `x ↦ F(mkSpacetimePt4 s x)` is `C^∞` and
  -- `(2 * P_box)`-periodic, and `(s, x) ↦ iterDerivVec3 α (fun y => F(mkSpacetimePt4 s y)) x` is
  -- continuous on the compact box `[-|T|, |T|] × [-P_box, P_box]³`!
  let T_pos : ℝ := max 1 |T|
  let K_box : Set SpacetimePt4 :=
    {z : SpacetimePt4 | z 0 ∈ Icc (-T_pos) T_pos ∧
      ∀ i : Fin 3, z (spatialIdx4 i) ∈ Icc (-P_box) P_box}
  have hK_closed : IsClosed K_box := by
    have hK_eq : K_box =
        {z : SpacetimePt4 | z 0 ∈ Icc (-T_pos) T_pos} ∩
        ⋂ i : Fin 3, {z : SpacetimePt4 | z (spatialIdx4 i) ∈ Icc (-P_box) P_box} := by
      ext z; simp [K_box]
    rw [hK_eq]
    exact (isClosed_Icc.preimage (coordCLM4 0).continuous).inter
      (isClosed_iInter fun i => isClosed_Icc.preimage (coordCLM4 (spatialIdx4 i)).continuous)
  have hK_bdd : Bornology.IsBounded K_box := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : SpacetimePt4)]
    let B_c : ℝ := max T_pos P_box
    have hBc_nn : 0 ≤ B_c := le_trans hP.le (le_max_right _ _)
    refine ⟨2 * B_c, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ μ : Fin 4, ‖z μ‖ ^ 2 ≤ 4 * B_c ^ 2 := by
      have h0 : ‖z 0‖ ^ 2 ≤ B_c ^ 2 := by
        rw [Real.norm_eq_abs]
        have ha : |z 0| ≤ B_c := le_trans (abs_le.mpr hz.1) (le_max_left _ _)
        nlinarith [abs_nonneg (z 0), hBc_nn, ha]
      have hsp : ∀ i : Fin 3, ‖z (spatialIdx4 i)‖ ^ 2 ≤ B_c ^ 2 := by
        intro i
        rw [Real.norm_eq_abs]
        have ha : |z (spatialIdx4 i)| ≤ B_c :=
          le_trans (abs_le.mpr (hz.2 i)) (le_max_right _ _)
        nlinarith [abs_nonneg (z (spatialIdx4 i)), hBc_nn, ha]
      have h1 : ‖z 1‖ ^ 2 ≤ B_c ^ 2 := hsp 0
      have h2 : ‖z 2‖ ^ 2 ≤ B_c ^ 2 := hsp 1
      have h3 : ‖z 3‖ ^ 2 ≤ B_c ^ 2 := hsp 2
      simp only [Fin.sum_univ_four]
      linarith
    calc Real.sqrt (∑ μ : Fin 4, ‖z μ‖ ^ 2)
        ≤ Real.sqrt (4 * B_c ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * B_c := by
          rw [show (4 : ℝ) * B_c ^ 2 = (2 * B_c) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  have hK_cpt : IsCompact K_box := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩
  -- Relate `iterDerivVec3 α (fun x => F (mkSpacetimePt4 s x)) x` to iterated spacetime `pderivE4`:
  have hmk_cd : ∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => mkSpacetimePt4 s x) := by
    intro s
    have hfn : (fun x : Vec3 => mkSpacetimePt4 s x) =
        fun x : Vec3 => s • basisE4 0 + ∑ i : Fin 3, (x i) • basisE4 (spatialIdx4 i) := by
      funext x; ext μ
      fin_cases μ <;>
        simp [mkSpacetimePt4, spatialIdx4, basisE4, EuclideanSpace.single, Fin.sum_univ_three]
    rw [hfn]
    refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i : Vec3 →L[ℝ] ℝ).contDiff).smul contDiff_const
  let iterSpDeriv4 : List (Fin 3) → (SpacetimePt4 → ℝ) → (SpacetimePt4 → ℝ) :=
    fun α G => List.foldr (fun i H => pderivE4 (spatialIdx4 i) H) G α
  have hiter4_cd : ∀ (α : List (Fin 3)), ContDiff ℝ (⊤ : ℕ∞) (iterSpDeriv4 α F) := by
    intro α
    induction α with
    | nil => exact hF_cd
    | cons i α ih =>
        change ContDiff ℝ (⊤ : ℕ∞)
          (fun q => (ContinuousLinearMap.apply ℝ ℝ (basisE4 (spatialIdx4 i)))
            (fderiv ℝ (iterSpDeriv4 α F) q))
        exact (ContinuousLinearMap.apply ℝ ℝ (basisE4 (spatialIdx4 i))).contDiff.comp
          (ih.fderiv_right (by simp))
  have hiter_eq : ∀ (α : List (Fin 3)) (s : ℝ) (x : Vec3),
      iterDerivVec3 α (fun y => F (mkSpacetimePt4 s y)) x =
        iterSpDeriv4 α F (mkSpacetimePt4 s x) := by
    intro α s
    induction α with
    | nil => intro x; rfl
    | cons i α ih =>
        intro x
        dsimp only [iterDerivVec3, pderivVec3]
        have hfn : iterDerivVec3 α (fun y => F (mkSpacetimePt4 s y)) =
            fun y => iterSpDeriv4 α F (mkSpacetimePt4 s y) := funext ih
        rw [hfn]
        let G := iterSpDeriv4 α F
        have hG_diff : DifferentiableAt ℝ G (mkSpacetimePt4 s x) :=
          (hiter4_cd α).differentiable (by simp) _
        have hd1 : HasDerivAt (fun t : ℝ => G (mkSpacetimePt4 s (x + t • basisVec3 i)))
            (fderiv ℝ (fun y => G (mkSpacetimePt4 s y)) x (basisVec3 i)) 0 := by
          have hcomp_diff : DifferentiableAt ℝ (fun y => G (mkSpacetimePt4 s y)) x :=
            hG_diff.comp x ((hmk_cd s).differentiable (by simp) x)
          have hfd : HasFDerivAt (fun y => G (mkSpacetimePt4 s y))
              (fderiv ℝ (fun y => G (mkSpacetimePt4 s y)) x) (x + (0 : ℝ) • basisVec3 i) := by
            simpa using hcomp_diff.hasFDerivAt
          have hc : HasDerivAt (fun t : ℝ => x + t • basisVec3 i) (basisVec3 i) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 i)).const_add x
          exact hfd.comp_hasDerivAt 0 hc
        have hd2 : HasDerivAt (fun t : ℝ => G (mkSpacetimePt4 s (x + t • basisVec3 i)))
            (pderivE4 (spatialIdx4 i) G (mkSpacetimePt4 s x)) 0 := by
          have hfn_l : (fun t : ℝ => G (mkSpacetimePt4 s (x + t • basisVec3 i))) =
              fun t : ℝ => G (mkSpacetimePt4 s x + t • basisE4 (spatialIdx4 i)) := by
            funext t; congr 1; ext μ
            fin_cases μ <;> fin_cases i <;>
              simp [mkSpacetimePt4, spatialIdx4, basisVec3, basisE4, EuclideanSpace.single]
          rw [hfn_l]
          have hfd : HasFDerivAt G (fderiv ℝ G (mkSpacetimePt4 s x))
              (mkSpacetimePt4 s x + (0 : ℝ) • basisE4 (spatialIdx4 i)) := by
            simpa using hG_diff.hasFDerivAt
          have hc : HasDerivAt (fun t : ℝ => mkSpacetimePt4 s x + t • basisE4 (spatialIdx4 i))
              (basisE4 (spatialIdx4 i)) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisE4 (spatialIdx4 i))).const_add
              (mkSpacetimePt4 s x)
          exact hfd.comp_hasDerivAt 0 hc
        exact hd1.unique hd2
  -- Periodicity `iterSpDeriv4 α F (z + (2 * P_box) • basisE4 (spatialIdx4 j)) = iterSpDeriv4 α F z`:
  have hiter4_per : ∀ (α : List (Fin 3)) (z : SpacetimePt4) (j : Fin 3),
      iterSpDeriv4 α F (z + (2 * P_box) • basisE4 (spatialIdx4 j)) = iterSpDeriv4 α F z := by
    intro α
    induction α with
    | nil => exact hF_per
    | cons i α ih =>
        intro z j
        exact pderivE4_periodic_of_periodic (fun w => ih w j) (spatialIdx4 i) z
  -- Every `x : Vec3` can be shifted modulo `2 * P_box` into `[-P_box, P_box]³`!
  have hexists_rep : ∀ x : Vec3, ∃ y : Vec3,
      (∀ i : Fin 3, y i ∈ Icc (-P_box) P_box) ∧
      ∀ α : List (Fin 3), ∀ s : ℝ,
        iterSpDeriv4 α F (mkSpacetimePt4 s x) = iterSpDeriv4 α F (mkSpacetimePt4 s y) := by
    intro x
    let L : ℝ := 2 * P_box
    have hL : 0 < L := by dsimp only [L]; positivity
    let q : Fin 3 → ℤ := fun i => Int.floor ((x i + P_box) / L)
    let y : Vec3 := x - ∑ i : Fin 3, ((q i : ℝ) * L) • basisVec3 i
    refine ⟨y, fun i => ?_, fun α s => ?_⟩
    · have hyi : y i = x i - (q i : ℝ) * L := by
        dsimp only [y]
        fin_cases i <;>
          simp [Fin.sum_univ_three, basisVec3, EuclideanSpace.single]
      rw [hyi]
      have hfl1 : (q i : ℝ) ≤ (x i + P_box) / L := Int.floor_le _
      have hfl2 : (x i + P_box) / L < (q i : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 := (le_div_iff₀ hL).mp hfl1
      have hm2 := (div_lt_iff₀ hL).mp hfl2
      exact ⟨by dsimp only [L] at hm1; linarith, by dsimp only [L] at hm2; linarith⟩
    · -- Shift integer multiples `(q i : ℤ)` along each spatial direction `i = 0, 1, 2`.
      have hint_shift : ∀ (j : Fin 3) (n : ℤ) (z : SpacetimePt4),
          iterSpDeriv4 α F (z + ((n : ℝ) * L) • basisE4 (spatialIdx4 j)) = iterSpDeriv4 α F z := by
        intro j n
        induction n using Int.induction_on with
        | zero => intro z; simp
        | succ m ih =>
            intro z
            let mZ : ℤ := (m : ℤ)
            change iterSpDeriv4 α F (z + (((mZ + 1 : ℤ) : ℝ) * L) • basisE4 (spatialIdx4 j)) = _
            have hrw : z + (((mZ + 1 : ℤ) : ℝ) * L) • basisE4 (spatialIdx4 j) =
                (z + ((mZ : ℝ) * L) • basisE4 (spatialIdx4 j)) + L • basisE4 (spatialIdx4 j) := by
              rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_smul, add_assoc]
            rw [hrw, hiter4_per α _ j, ih]
        | pred m ih =>
            intro z
            let mZ : ℤ := -(m : ℤ)
            change iterSpDeriv4 α F (z + (((mZ - 1 : ℤ) : ℝ) * L) • basisE4 (spatialIdx4 j)) = _
            have hrw : (z + (((mZ - 1 : ℤ) : ℝ) * L) • basisE4 (spatialIdx4 j)) +
                L • basisE4 (spatialIdx4 j) =
                z + ((mZ : ℝ) * L) • basisE4 (spatialIdx4 j) := by
              rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_smul]
              abel
            rw [← hiter4_per α _ j, hrw, ih]
      have hpt_eq : mkSpacetimePt4 s x =
          ((mkSpacetimePt4 s y + ((q 0 : ℝ) * L) • basisE4 (spatialIdx4 0)) +
            ((q 1 : ℝ) * L) • basisE4 (spatialIdx4 1)) +
          ((q 2 : ℝ) * L) • basisE4 (spatialIdx4 2) := by
        ext μ
        dsimp only [y]
        fin_cases μ <;>
          simp [mkSpacetimePt4, spatialIdx4, basisVec3, basisE4, EuclideanSpace.single,
            Fin.sum_univ_three]
      rw [hpt_eq, hint_shift 2 (q 2), hint_shift 1 (q 1), hint_shift 0 (q 0)]
  -- Take a uniform bound `M_max ≥ 0` over the finite sum `∑_{α ∈ multiIndicesUpTo3 k} |iterSpDeriv4 α F z|`
  -- on `z ∈ K_box`!
  let Φ_sum : SpacetimePt4 → ℝ :=
    fun z => ∑ α ∈ multiIndicesUpTo3 k, |iterSpDeriv4 α F z|
  have hΦ_cont : Continuous Φ_sum :=
    continuous_finsetSum _ fun α _ => (hiter4_cd α).continuous.abs
  obtain ⟨M_raw, hM_raw⟩ := hK_cpt.exists_bound_of_continuousOn hΦ_cont.continuousOn
  let M_single : ℝ := max 0 M_raw
  have hM_single_nn : 0 ≤ M_single := le_max_left 0 M_raw
  have hα_bd : ∀ α ∈ multiIndicesUpTo3 k, ∀ s ∈ Icc (-T) T, ∀ x : Vec3,
      |iterDerivVec3 α (fun y => F (mkSpacetimePt4 s y)) x| ≤ M_single := by
    intro α hα s hs x
    rw [hiter_eq α s x]
    obtain ⟨y, hy_box, hy_eq⟩ := hexists_rep x
    rw [hy_eq α s]
    have hz_mem : mkSpacetimePt4 s y ∈ K_box := by
      refine ⟨?_, fun i => ?_⟩
      · rw [mkSpacetimePt4_zero]
        have hs_abs : |s| ≤ T_pos := le_trans
          (abs_le.mpr ⟨by linarith [hs.1, hs.2, le_abs_self T, neg_abs_le T],
            by linarith [hs.1, hs.2, le_abs_self T, neg_abs_le T]⟩)
          (le_max_right 1 |T|)
        exact abs_le.mp hs_abs
      · have hsp : mkSpacetimePt4 s y (spatialIdx4 i) = y i := by
          fin_cases i <;> rfl
        rw [hsp]; exact hy_box i
    have hle1 : |iterSpDeriv4 α F (mkSpacetimePt4 s y)| ≤ Φ_sum (mkSpacetimePt4 s y) := by
      dsimp only [Φ_sum]
      exact Finset.single_le_sum
        (f := fun β => |iterSpDeriv4 β F (mkSpacetimePt4 s y)|)
        (fun _ _ => abs_nonneg _) hα
    have hle2 : Φ_sum (mkSpacetimePt4 s y) ≤ M_raw :=
      le_of_abs_le (by simpa [Real.norm_eq_abs] using hM_raw _ hz_mem)
    exact le_trans hle1 (le_trans hle2 (le_max_right 0 M_raw))
  let B_F : ℝ := ((multiIndicesUpTo3 k).card : ℝ) * M_single
  refine ⟨B_F, mul_nonneg (Nat.cast_nonneg _) hM_single_nn, ?_⟩
  intro N _ s hs h u_s
  have hFs_per : ∀ (x : Vec3) (i : Fin 3),
      F (mkSpacetimePt4 s (x + (2 * P_box) • basisVec3 i)) = F (mkSpacetimePt4 s x) := by
    intro x i
    have hpt : mkSpacetimePt4 s (x + (2 * P_box) • basisVec3 i) =
        mkSpacetimePt4 s x + (2 * P_box) • basisE4 (spatialIdx4 i) := by
      ext μ
      fin_cases μ <;> fin_cases i <;>
        simp [mkSpacetimePt4, spatialIdx4, basisVec3, basisE4, EuclideanSpace.single]
    rw [hpt, hF_per _ i]
  have hFs_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => F (mkSpacetimePt4 s x)) :=
    hF_cd.comp (hmk_cd s)
  have hEach : ∀ α ∈ multiIndicesUpTo3 k,
      gridSupNorm (gridIterFwdDiff h α u_s) ≤ M_single ∧
      gridL2Norm h (gridIterFwdDiff h α u_s) ≤ (2 * P_box) ^ ((3 : ℝ) / 2) * M_single :=
    fun α hα => gridIterFwdDiff_sample_bounds hP α hFs_cd hFs_per (hα_bd α hα s hs)
  refine ⟨?_, ?_⟩
  · calc gridDiffSupNorm h k u_s
        ≤ ∑ _α ∈ multiIndicesUpTo3 k, M_single :=
          Finset.sum_le_sum fun α hα => (hEach α hα).1
      _ = B_F := by simp [Finset.sum_const, nsmul_eq_mul, B_F]
  · calc gridSobolevNorm h k u_s
        ≤ ∑ _α ∈ multiIndicesUpTo3 k, ((2 * P_box) ^ ((3 : ℝ) / 2) * M_single) :=
          Finset.sum_le_sum fun α hα => (hEach α hα).2
      _ = (2 * P_box) ^ ((3 : ℝ) / 2) * B_F := by
          simp only [Finset.sum_const, nsmul_eq_mul, B_F]; ring


lemma TameGridBound.mono {N : ℕ} [NeZero N] {h : ℝ} {k : ℕ} {W : ℝ} (hW : 0 ≤ W)
    {f : Grid3 N → ℝ} {M H M' H' : ℝ}
    (hf : TameGridBound h k W f M H) (hM : M ≤ M') (hH : H ≤ H') :
    TameGridBound h k W f M' H' :=
  ⟨le_trans hf.sup_nn hM, le_trans hf.h2_nn hH,
   le_trans hf.sup_le hM,
   le_trans hf.h2_le (mul_le_mul_of_nonneg_right hH (by linarith))⟩

/-- Universal product blow-up factor for symmetric `(M, M)` tame grid bounds of order `k`. -/
def tameProdFactor (k : ℕ) : ℝ :=
  ((multiIndicesUpTo3 ((k + 1) / 2)).card : ℝ) * (2 : ℝ) ^ ((k + 1) / 2) +
  2 * (((multiIndicesUpTo3 k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) + 1

lemma tameProdFactor_pos (k : ℕ) : 0 < tameProdFactor k := by
  dsimp only [tameProdFactor]; positivity

private lemma TameGridBound.mul_same {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    {k : ℕ} {W : ℝ} (hW : 0 ≤ W)
    {f₁ f₂ : Grid3 N → ℝ} {M₁ M₂ : ℝ}
    (hf₁ : TameGridBound h k W f₁ M₁ M₁) (hf₂ : TameGridBound h k W f₂ M₂ M₂) :
    TameGridBound h k W (fun m => f₁ m * f₂ m)
      (tameProdFactor k * M₁ * M₂) (tameProdFactor k * M₁ * M₂) := by
  let C_sup : ℝ := ((multiIndicesUpTo3 ((k + 1) / 2)).card : ℝ) * (2 : ℝ) ^ ((k + 1) / 2)
  let C_tame : ℝ := ((multiIndicesUpTo3 k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k
  have hm := hf₁.mul hh hf₂
  dsimp only at hm
  have h12 : 0 ≤ M₁ * M₂ := mul_nonneg hf₁.sup_nn hf₂.sup_nn
  have hc1 : C_sup ≤ tameProdFactor k := by
    change C_sup ≤ C_sup + 2 * C_tame + 1
    have : 0 ≤ C_tame := by dsimp only [C_tame]; positivity
    linarith
  have hc2 : 2 * C_tame ≤ tameProdFactor k := by
    change 2 * C_tame ≤ C_sup + 2 * C_tame + 1
    have : 0 ≤ C_sup := by dsimp only [C_sup]; positivity
    linarith
  exact hm.mono hW (by nlinarith) (by nlinarith)

/-- Step 1: uniform `(W^{1, ∞}_h, W^{⌊(k+1)/2⌋, ∞}_h, H^k_h)` bounds on `(symPart4 (w · 0))⁻¹`. -/
private lemma exists_tame_inv_symG {P_box : ℝ} (hP_box : 0 < P_box)
    (k : ℕ) (B_w_sup : ℝ) :
    ∃ C_Ginv : ℝ, 0 ≤ C_Ginv ∧
      ∀ (N : ℕ) [NeZero N], ∀ w : GridWaveState N,
        (∀ m c, (w m c).IsSymm) →
        (∀ m, matL1Norm4 (w m 0 - etaMat4) ≤ 1 / 5) →
        gridWaveStateSupSum (2 * P_box / (N : ℝ)) (max 1 ((k + 1) / 2)) w ≤ B_w_sup →
        let h : ℝ := 2 * P_box / (N : ℝ)
        let W : ℝ := gridWaveStateSobolevSum h k w
        (∀ a b : Fin 4,
          gridDiffSupNorm h 1 (fun m => (symPart4 (w m 0))⁻¹ a b) ≤ C_Ginv) ∧
        (∀ a b : Fin 4,
          TameGridBound h k W (fun m => (symPart4 (w m 0))⁻¹ a b) C_Ginv C_Ginv) := by
  let B_pos : ℝ := max 0 B_w_sup
  have hBp_nn : 0 ≤ B_pos := le_max_left 0 B_w_sup
  let M1 : ℝ := invMatrixSupBound 20 1 B_pos
  let Mk : ℝ := invMatrixSupBound 20 ((k + 1) / 2) B_pos
  let Hk : ℝ := invMatrixSobolevCoeff P_box 20 k B_pos
  have hM1_nn : 0 ≤ M1 := invMatrixSupBound_nonneg (by norm_num) 1 hBp_nn
  have hMk_nn : 0 ≤ Mk := invMatrixSupBound_nonneg (by norm_num) _ hBp_nn
  have hHk_nn : 0 ≤ Hk := invMatrixSobolevCoeff_nonneg hP_box (by norm_num) k hBp_nn
  refine ⟨M1 + Mk + Hk, by positivity, ?_⟩
  intro N _ w hw_sym hw_near hw_sup h W
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hW_nn : 0 ≤ W := gridWaveStateSobolevSum_nonneg h k w
  have hsym0 : ∀ m : Grid3 N, symPart4 (w m 0) = w m 0 := fun m => symPart4_eq_self (hw_sym m 0)
  have hnear_sym : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w m 0) - etaMat4) ≤ 1 / 5 := by
    intro m; rw [hsym0 m]; exact hw_near m
  have hG_unit : ∀ m : Grid3 N, IsUnit (symPart4 (w m 0)).det :=
    fun m => (near_etaMat4_invertible_and_inv_bound (hnear_sym m)).1
  have hGinv0 : ∑ a : Fin 4, ∑ b : Fin 4,
      gridSupNorm (fun m => (symPart4 (w m 0))⁻¹ a b) ≤ 20 := by
    have hentry : ∀ a b : Fin 4, gridSupNorm (fun m => (symPart4 (w m 0))⁻¹ a b) ≤ 5 / 4 := by
      intro a b
      refine gridSupNorm_le_iff.mpr fun m => ?_
      have hl1 := (near_etaMat4_invertible_and_inv_bound (hnear_sym m)).2.2
      have h1 : |(symPart4 (w m 0))⁻¹ a b - etaMat4 a b| ≤ 1 / 4 := by
        have ha := abs_entry_le_matL1Norm4 ((symPart4 (w m 0))⁻¹ - etaMat4) a b
        rw [Matrix.sub_apply] at ha
        linarith [ha, hl1, hnear_sym m]
      have heta : |etaMat4 a b| ≤ 1 := by
        dsimp only [etaMat4, minkowskiMetric4]
        fin_cases a <;> fin_cases b <;> norm_num
      have htri : |(symPart4 (w m 0))⁻¹ a b| ≤
          |etaMat4 a b| + |(symPart4 (w m 0))⁻¹ a b - etaMat4 a b| := by
        have heq : (symPart4 (w m 0))⁻¹ a b =
            etaMat4 a b + ((symPart4 (w m 0))⁻¹ a b - etaMat4 a b) := by ring
        (conv_lhs => rw [heq]); exact abs_add_le _ _
      linarith
    calc ∑ a : Fin 4, ∑ b : Fin 4, gridSupNorm (fun m => (symPart4 (w m 0))⁻¹ a b)
        ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, (5 / 4 : ℝ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b
      _ = 20 := by norm_num
  have hG_sup_r : ∀ r : ℕ, r ≤ max 1 ((k + 1) / 2) →
      ∑ a : Fin 4, ∑ b : Fin 4, gridDiffSupNorm h r (fun m => symPart4 (w m 0) a b) ≤ B_pos := by
    intro r hr
    have hslot : ∑ a : Fin 4, ∑ b : Fin 4,
        gridDiffSupNorm h (max 1 ((k + 1) / 2)) (fun m => w m 0 a b) ≤
        gridWaveStateSupSum h (max 1 ((k + 1) / 2)) w :=
      Finset.single_le_sum
        (f := fun c : Fin 5 => ∑ a : Fin 4, ∑ b : Fin 4,
          gridDiffSupNorm h (max 1 ((k + 1) / 2)) (fun m => w m c a b))
        (fun c _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          gridDiffSupNorm_nonneg _ _ _)
        (Finset.mem_univ (0 : Fin 5))
    have h0_le : ∑ a : Fin 4, ∑ b : Fin 4, gridDiffSupNorm h r (fun m => symPart4 (w m 0) a b) ≤
        gridWaveStateSupSum h (max 1 ((k + 1) / 2)) w := by
      refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_) hslot
      have hfn : (fun m => symPart4 (w m 0) a b) = fun m => w m 0 a b :=
        funext fun m => by rw [hsym0 m]
      rw [hfn]; exact gridDiffSupNorm_mono h hr _
    exact le_trans h0_le (le_trans hw_sup (le_max_right 0 B_w_sup))
  have hG_h2 : ∑ a : Fin 4, ∑ b : Fin 4,
      gridSobolevNorm h k (fun m => symPart4 (w m 0) a b) ≤ W := by
    have hfn : ∀ a b : Fin 4, (fun m => symPart4 (w m 0) a b) = fun m => w m 0 a b :=
      fun a b => funext fun m => by rw [hsym0 m]
    simp_rw [hfn]
    exact Finset.single_le_sum
      (f := fun c : Fin 5 => ∑ a : Fin 4, ∑ b : Fin 4, gridSobolevNorm h k (fun m => w m c a b))
      (fun c _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        gridSobolevNorm_nonneg _ _ _)
      (Finset.mem_univ (0 : Fin 5))
  have h20 : (0 : ℝ) ≤ 20 := by norm_num
  have hsup1 := gridDiffSupNorm_inv_matrix_le hh_pos.ne' hG_unit h20 hGinv0 1 hBp_nn
    (hG_sup_r 1 (le_max_left _ _))
  have hsupk := gridDiffSupNorm_inv_matrix_le hh_pos.ne' hG_unit h20 hGinv0 ((k + 1) / 2)
    hBp_nn (hG_sup_r ((k + 1) / 2) (le_max_right _ _))
  have hh2_raw := gridSobolevNorm_inv_matrix_tame hP_box hG_unit h20 hGinv0 k hBp_nn
    (hG_sup_r ((k + 1) / 2) (le_max_right _ _))
  dsimp only at hh2_raw
  have hh2 : ∑ a : Fin 4, ∑ b : Fin 4,
      gridSobolevNorm h k (fun m => (symPart4 (w m 0))⁻¹ a b) ≤ Hk * (1 + W) :=
    le_trans hh2_raw (mul_le_mul_of_nonneg_left (by linarith [hG_h2]) hHk_nn)
  have h2_sum : ∀ (a b : Fin 4) (F : Fin 4 → Fin 4 → ℝ), (∀ p q, 0 ≤ F p q) →
      F a b ≤ ∑ p : Fin 4, ∑ q : Fin 4, F p q := fun a b F hF =>
    le_trans (Finset.single_le_sum (f := fun q => F a q) (fun q _ => hF a q) (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun p => ∑ q, F p q)
        (fun p _ => Finset.sum_nonneg fun q _ => hF p q) (Finset.mem_univ a))
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have h1 := le_trans (h2_sum a b (fun p q => gridDiffSupNorm h 1
      (fun m => (symPart4 (w m 0))⁻¹ p q)) (fun _ _ => gridDiffSupNorm_nonneg _ _ _)) hsup1
    linarith
  · have hs := le_trans (h2_sum a b (fun p q => gridDiffSupNorm h ((k + 1) / 2)
      (fun m => (symPart4 (w m 0))⁻¹ p q)) (fun _ _ => gridDiffSupNorm_nonneg _ _ _)) hsupk
    have hl := le_trans (h2_sum a b (fun p q => gridSobolevNorm h k
      (fun m => (symPart4 (w m 0))⁻¹ p q)) (fun _ _ => gridSobolevNorm_nonneg _ _ _)) hh2
    exact (⟨hMk_nn, hHk_nn, hs, hl⟩ : TameGridBound h k W _ Mk Hk).mono hW_nn
      (by linarith) (by linarith)

/-- Step 2: uniform `TameGridBound` on `(redWaveA0 (w · 0))⁻¹` and `redWaveAk (w · 0) i`. -/
private lemma exists_tame_A0inv_and_Ak {P_box : ℝ} (hP_box : 0 < P_box)
    (k : ℕ) (B_w_sup : ℝ) :
    ∃ C_A : ℝ, 0 ≤ C_A ∧
      ∀ (N : ℕ) [NeZero N], ∀ w : GridWaveState N,
        (∀ m c, (w m c).IsSymm) →
        (∀ m, matL1Norm4 (w m 0 - etaMat4) ≤ 1 / 5) →
        gridWaveStateSupSum (2 * P_box / (N : ℝ)) (max 1 ((k + 1) / 2)) w ≤ B_w_sup →
        let h : ℝ := 2 * P_box / (N : ℝ)
        let W : ℝ := gridWaveStateSobolevSum h k w
        (∀ (i : Fin 3) (a b : Fin 5),
          gridSupNorm (gridFwdDiff h i (fun m => redWaveAk (w m 0) i a b)) ≤ C_A) ∧
        (∀ (i : Fin 3) (a b : Fin 5),
          TameGridBound h k W (fun m => redWaveAk (w m 0) i a b) C_A C_A) ∧
        (∀ a b : Fin 5,
          TameGridBound h k W (fun m => (redWaveA0 (w m 0))⁻¹ a b) C_A C_A) := by
  obtain ⟨C_Ginv, hCG_nn, hGinv_all⟩ := exists_tame_inv_symG hP_box k B_w_sup
  let M_A0e : ℝ := 1 + (2 * P_box) ^ ((3 : ℝ) / 2) + C_Ginv
  let M_A0s : ℝ := 25 * M_A0e
  have hMA0e_nn : 0 ≤ M_A0e := by dsimp only [M_A0e]; positivity
  have hMA0s_nn : 0 ≤ M_A0s := by dsimp only [M_A0s]; positivity
  let M_A0i : ℝ := invMatrixSupBound 50 ((k + 1) / 2) M_A0s
  let H_A0i : ℝ := invMatrixSobolevCoeff P_box 50 k M_A0s * (1 + M_A0s)
  have hMA0i_nn : 0 ≤ M_A0i := invMatrixSupBound_nonneg (by norm_num) _ hMA0s_nn
  have hHA0i_nn : 0 ≤ H_A0i := mul_nonneg
    (invMatrixSobolevCoeff_nonneg hP_box (by norm_num) k hMA0s_nn) (by positivity)
  let C_A : ℝ := 2 * C_Ginv + M_A0i + H_A0i
  refine ⟨C_A, by dsimp only [C_A]; positivity, ?_⟩
  intro N _ w hw_sym hw_near hw_sup h W
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hW_nn : 0 ≤ W := gridWaveStateSobolevSum_nonneg h k w
  obtain ⟨hGinv_d1, hGinv_t⟩ := hGinv_all N w hw_sym hw_near hw_sup
  have hnear_sym : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w m 0) - etaMat4) ≤ 1 / 5 := by
    intro m; rw [symPart4_eq_self (hw_sym m 0)]; exact hw_near m
  let Ginv : Grid3 N → Matrix (Fin 4) (Fin 4) ℝ := fun m => (symPart4 (w m 0))⁻¹
  have hGinv_d1' : ∀ (i : Fin 3) (p q : Fin 4),
      gridSupNorm (gridFwdDiff h i (fun m => Ginv m p q)) ≤ C_Ginv := by
    intro i p q
    have hmem : [i] ∈ multiIndicesUpTo3 1 := mem_multiIndicesUpTo3_iff.mpr (by simp)
    exact le_trans
      (Finset.single_le_sum
        (f := fun α => gridSupNorm (gridIterFwdDiff h α (fun m => Ginv m p q)))
        (fun _ _ => gridSupNorm_nonneg _) hmem)
      (hGinv_d1 p q)
  have hGinv_t' : ∀ p q : Fin 4, TameGridBound h k W (fun m => Ginv m p q) C_Ginv C_Ginv := hGinv_t
  have hAk_both : ∀ (i : Fin 3) (a b : Fin 5),
      gridSupNorm (gridFwdDiff h i (fun m => redWaveAk (w m 0) i a b)) ≤ 2 * C_Ginv ∧
      TameGridBound h k W (fun m => redWaveAk (w m 0) i a b) (2 * C_Ginv) (2 * C_Ginv) := by
    intro i a b
    have hzero_case : (fun m => redWaveAk (w m 0) i a b) = (fun _ => 0) →
        gridSupNorm (gridFwdDiff h i (fun m => redWaveAk (w m 0) i a b)) ≤ 2 * C_Ginv ∧
        TameGridBound h k W (fun m => redWaveAk (w m 0) i a b) (2 * C_Ginv) (2 * C_Ginv) := by
      intro hfn; rw [hfn]
      have h0 : gridFwdDiff h i (fun _ : Grid3 N => (0 : ℝ)) = fun _ => 0 := by
        funext m; simp [gridFwdDiff]
      refine ⟨by rw [h0]; exact le_trans (gridSupNorm_le_iff.mpr fun _ => le_of_eq abs_zero) (by positivity),
        (TameGridBound.zero h k hW_nn).mono hW_nn (by positivity) (by positivity)⟩
    have hneg_case : ∀ p q : Fin 4,
        (fun m => redWaveAk (w m 0) i a b) = (fun m => - Ginv m p q) →
        gridSupNorm (gridFwdDiff h i (fun m => redWaveAk (w m 0) i a b)) ≤ 2 * C_Ginv ∧
        TameGridBound h k W (fun m => redWaveAk (w m 0) i a b) (2 * C_Ginv) (2 * C_Ginv) := by
      intro p q hfn; rw [hfn]
      refine ⟨?_, (hGinv_t' p q).neg.mono hW_nn (by linarith) (by linarith)⟩
      have hneg_d : gridFwdDiff h i (fun m => - Ginv m p q) =
          fun m => - gridFwdDiff h i (fun n => Ginv n p q) m :=
        gridIterFwdDiff_neg h [i] (fun n => Ginv n p q)
      rw [hneg_d]
      have hs : gridSupNorm (fun m => - gridFwdDiff h i (fun n => Ginv n p q) m) =
          gridSupNorm (gridFwdDiff h i (fun n => Ginv n p q)) := by
        dsimp only [gridSupNorm]; congr 1; funext m; exact abs_neg _
      rw [hs]; linarith [hGinv_d1' i p q]
    by_cases h11 : a = 1 ∧ b = 1
    · have hfn : (fun m => redWaveAk (w m 0) i a b) =
          fun m => (-2 : ℝ) * Ginv m 0 (spatialIdx4 i) := by
        funext m; dsimp only [redWaveAk, Matrix.of_apply, Ginv]; simp [h11.1, h11.2]
      rw [hfn]
      refine ⟨?_, ?_⟩
      · have hcm : gridFwdDiff h i (fun m => (-2 : ℝ) * Ginv m 0 (spatialIdx4 i)) =
            fun m => (-2 : ℝ) * gridFwdDiff h i (fun n => Ginv n 0 (spatialIdx4 i)) m :=
          gridIterFwdDiff_const_mul h [i] (-2) (fun n => Ginv n 0 (spatialIdx4 i))
        rw [hcm]
        refine le_trans (gridSupNorm_le_iff.mpr fun m => ?_)
          (mul_le_mul_of_nonneg_left (hGinv_d1' i 0 (spatialIdx4 i)) (by norm_num))
        rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (abs_le_gridSupNorm _ m) (by norm_num)
      · have hm := (hGinv_t' 0 (spatialIdx4 i)).const_mul hh_pos.le (-2)
        rwa [show |(-2 : ℝ)| = 2 by norm_num] at hm
    · by_cases ha1 : a = 1
      · have hb_ne1 : b ≠ 1 := fun hb1 => h11 ⟨ha1, hb1⟩
        by_cases hb2 : 2 ≤ b.val
        · exact hneg_case (spatialIdx4 i) (spatialIdx4 ⟨b.val - 2, by omega⟩)
            (by funext m; dsimp only [redWaveAk, Matrix.of_apply, Ginv]; simp [ha1, hb_ne1, hb2])
        · exact hzero_case
            (by funext m; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb_ne1, hb2])
      · by_cases hb1 : b = 1
        · by_cases ha2 : 2 ≤ a.val
          · exact hneg_case (spatialIdx4 ⟨a.val - 2, by omega⟩) (spatialIdx4 i)
              (by funext m; dsimp only [redWaveAk, Matrix.of_apply, Ginv]; simp [ha1, hb1, ha2])
          · exact hzero_case
              (by funext m; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb1, ha2])
        · exact hzero_case
            (by funext m; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb1])
  have hA0_t : ∀ a b : Fin 5,
      TameGridBound h k W (fun m => redWaveA0 (w m 0) a b) M_A0e M_A0e := by
    intro a b
    have hrp_nn : 0 ≤ (2 * P_box) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    by_cases h00 : a = 0 ∧ b = 0
    · have hfn : (fun m => redWaveA0 (w m 0) a b) = fun _ => (1 : ℝ) := by
        funext m; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00.1, h00.2]
      rw [hfn]
      have hc1 := TameGridBound.const (N := N) hP_box k hW_nn 1
      dsimp only at hc1; rw [abs_one, mul_one] at hc1
      exact hc1.mono hW_nn (by dsimp only [M_A0e]; linarith) (by dsimp only [M_A0e]; linarith)
    · by_cases h11 : a = 1 ∧ b = 1
      · have hfn : (fun m => redWaveA0 (w m 0) a b) = fun m => - Ginv m 0 0 := by
          funext m; dsimp only [redWaveA0, Matrix.of_apply, Ginv]; simp [h11.1, h11.2]
        rw [hfn]
        exact (hGinv_t' 0 0).neg.mono hW_nn
          (by dsimp only [M_A0e]; linarith) (by dsimp only [M_A0e]; linarith)
      · by_cases ha2 : 2 ≤ a.val
        · by_cases hb2 : 2 ≤ b.val
          · have hfn : (fun m => redWaveA0 (w m 0) a b) =
                fun m => Ginv m (spatialIdx4 ⟨a.val - 2, by omega⟩)
                  (spatialIdx4 ⟨b.val - 2, by omega⟩) := by
              funext m; dsimp only [redWaveA0, Matrix.of_apply, Ginv]; simp [h00, h11, ha2, hb2]
            rw [hfn]
            exact (hGinv_t' _ _).mono hW_nn
              (by dsimp only [M_A0e]; linarith) (by dsimp only [M_A0e]; linarith)
          · have hfn : (fun m => redWaveA0 (w m 0) a b) = fun _ => 0 := by
              funext m; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2, hb2]
            rw [hfn]; exact (TameGridBound.zero h k hW_nn).mono hW_nn hMA0e_nn hMA0e_nn
        · have hfn : (fun m => redWaveA0 (w m 0) a b) = fun _ => 0 := by
            funext m; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2]
          rw [hfn]; exact (TameGridBound.zero h k hW_nn).mono hW_nn hMA0e_nn hMA0e_nn
  have hA0_unit : ∀ m : Grid3 N, IsUnit (redWaveA0 (w m 0)).det :=
    fun m => (redWaveA0_posDef_and_quad_bounds (hnear_sym m)).2.2
  have hA0inv0 : ∑ a : Fin 5, ∑ b : Fin 5,
      gridSupNorm (fun m => (redWaveA0 (w m 0))⁻¹ a b) ≤ 50 := by
    have hentry : ∀ a b : Fin 5, gridSupNorm (fun m => (redWaveA0 (w m 0))⁻¹ a b) ≤ 2 := by
      intro a b
      refine gridSupNorm_le_iff.mpr fun m => ?_
      have hsq := redWaveA0_inv_mulVec_sq_le (hnear_sym m) (Pi.single b 1)
      have ha_le : (((redWaveA0 (w m 0))⁻¹.mulVec (Pi.single b 1)) a) ^ 2 ≤
          ∑ c : Fin 5, (((redWaveA0 (w m 0))⁻¹.mulVec (Pi.single b 1)) c) ^ 2 :=
        Finset.single_le_sum
          (f := fun c : Fin 5 => (((redWaveA0 (w m 0))⁻¹.mulVec (Pi.single b 1)) c) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have hmul_b : ((redWaveA0 (w m 0))⁻¹.mulVec (Pi.single b 1)) a =
          (redWaveA0 (w m 0))⁻¹ a b := by
        dsimp only [Matrix.mulVec, dotProduct]; simp [Pi.single_apply]
      have hs1 : ∑ c : Fin 5, ((Pi.single b (1 : ℝ) : Fin 5 → ℝ) c) ^ 2 = 1 := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hmul_b] at ha_le; rw [hs1, mul_one] at hsq
      have h4 : ((redWaveA0 (w m 0))⁻¹ a b) ^ 2 ≤ 4 := le_trans ha_le hsq
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg ((redWaveA0 (w m 0))⁻¹ a b + 2)],
        by nlinarith [sq_nonneg ((redWaveA0 (w m 0))⁻¹ a b - 2)]⟩
    calc ∑ a : Fin 5, ∑ b : Fin 5, gridSupNorm (fun m => (redWaveA0 (w m 0))⁻¹ a b)
        ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, (2 : ℝ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b
      _ = 50 := by norm_num
  have hA0_sup_s : ∑ a : Fin 5, ∑ b : Fin 5,
      gridDiffSupNorm h ((k + 1) / 2) (fun m => redWaveA0 (w m 0) a b) ≤ M_A0s := by
    calc ∑ a : Fin 5, ∑ b : Fin 5,
            gridDiffSupNorm h ((k + 1) / 2) (fun m => redWaveA0 (w m 0) a b)
        ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, M_A0e :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (hA0_t a b).sup_le
      _ = M_A0s := by dsimp only [M_A0s]; simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hA0_h2_s : ∑ a : Fin 5, ∑ b : Fin 5,
      gridSobolevNorm h k (fun m => redWaveA0 (w m 0) a b) ≤ M_A0s * (1 + W) := by
    calc ∑ a : Fin 5, ∑ b : Fin 5, gridSobolevNorm h k (fun m => redWaveA0 (w m 0) a b)
        ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, (M_A0e * (1 + W)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (hA0_t a b).h2_le
      _ = M_A0s * (1 + W) := by dsimp only [M_A0s]; simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h50 : (0 : ℝ) ≤ 50 := by norm_num
  have hA0i_sup := gridDiffSupNorm_inv_matrix_le hh_pos.ne' hA0_unit h50 hA0inv0
    ((k + 1) / 2) hMA0s_nn hA0_sup_s
  have hA0i_h2_raw := gridSobolevNorm_inv_matrix_tame hP_box hA0_unit h50 hA0inv0 k
    hMA0s_nn hA0_sup_s
  dsimp only at hA0i_h2_raw
  have hA0i_h2 : ∑ a : Fin 5, ∑ b : Fin 5,
      gridSobolevNorm h k (fun m => (redWaveA0 (w m 0))⁻¹ a b) ≤ H_A0i * (1 + W) := by
    have h1 : 1 + ∑ a : Fin 5, ∑ b : Fin 5,
        gridSobolevNorm h k (fun m => redWaveA0 (w m 0) a b) ≤ (1 + M_A0s) * (1 + W) := by
      nlinarith [hA0_h2_s, hW_nn, hMA0s_nn]
    calc ∑ a : Fin 5, ∑ b : Fin 5, gridSobolevNorm h k (fun m => (redWaveA0 (w m 0))⁻¹ a b)
        ≤ invMatrixSobolevCoeff P_box 50 k M_A0s * ((1 + M_A0s) * (1 + W)) :=
          le_trans hA0i_h2_raw (mul_le_mul_of_nonneg_left h1
            (invMatrixSobolevCoeff_nonneg hP_box h50 k hMA0s_nn))
      _ = H_A0i * (1 + W) := by dsimp only [H_A0i]; ring
  have h2_sum5 : ∀ (a b : Fin 5) (F : Fin 5 → Fin 5 → ℝ), (∀ p q, 0 ≤ F p q) →
      F a b ≤ ∑ p : Fin 5, ∑ q : Fin 5, F p q := fun a b F hF =>
    le_trans (Finset.single_le_sum (f := fun q => F a q) (fun q _ => hF a q) (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun p => ∑ q, F p q)
        (fun p _ => Finset.sum_nonneg fun q _ => hF p q) (Finset.mem_univ a))
  refine ⟨fun i a b => le_trans (hAk_both i a b).1 (by dsimp only [C_A]; linarith),
    fun i a b => (hAk_both i a b).2.mono hW_nn (by dsimp only [C_A]; linarith)
      (by dsimp only [C_A]; linarith),
    fun a b => ?_⟩
  have hs := le_trans (h2_sum5 a b (fun p q => gridDiffSupNorm h ((k + 1) / 2)
    (fun m => (redWaveA0 (w m 0))⁻¹ p q)) (fun _ _ => gridDiffSupNorm_nonneg _ _ _)) hA0i_sup
  have hl := le_trans (h2_sum5 a b (fun p q => gridSobolevNorm h k
    (fun m => (redWaveA0 (w m 0))⁻¹ p q)) (fun _ _ => gridSobolevNorm_nonneg _ _ _)) hA0i_h2
  exact (⟨hMA0i_nn, hHA0i_nn, hs, hl⟩ : TameGridBound h k W _ M_A0i H_A0i).mono hW_nn
    (by dsimp only [C_A]; linarith) (by dsimp only [C_A]; linarith)

/-- Step 3 (100% free of `Matrix.inv`): pure polynomial `TameGridBound` closure for
`reducedRicciRawLower4` on opaque matrix/vector grid fields `(G, G_inv, dG, P_f, dP_f)`. -/
private lemma exists_tame_reducedRicciRawLower4_poly (k : ℕ) (M₀ : ℝ) (hM₀ : 0 ≤ M₀) :
    ∃ M_raw : ℝ, 0 ≤ M_raw ∧
      ∀ {N : ℕ} [NeZero N] {h W : ℝ}, 0 < h → 0 ≤ W →
        ∀ (G G_inv : Grid3 N → Matrix (Fin 4) (Fin 4) ℝ)
          (dG : Grid3 N → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
          (P_f : Grid3 N → Fin 4 → ℝ) (dP_f : Grid3 N → Fin 4 → Fin 4 → ℝ),
          (∀ a b, TameGridBound h k W (fun m => G m a b) M₀ M₀) →
          (∀ a b, TameGridBound h k W (fun m => G_inv m a b) M₀ M₀) →
          (∀ c a b, TameGridBound h k W (fun m => dG m c a b) M₀ M₀) →
          (∀ lam, TameGridBound h k W (fun m => P_f m lam) M₀ M₀) →
          (∀ a lam, TameGridBound h k W (fun m => dP_f m a lam) M₀ M₀) →
          ∀ α β : Fin 4,
            TameGridBound h k W
              (fun m => reducedRicciRawLower4 (G m) (G_inv m) (dG m) (P_f m) (dP_f m) α β)
              M_raw M_raw := by
  have hKp : 0 < tameProdFactor k := tameProdFactor_pos k
  let M_chr : ℝ := 6 * tameProdFactor k * M₀ * M₀
  let M_invd : ℝ := 16 * tameProdFactor k * tameProdFactor k * M₀ * M₀ * M₀
  let M_chrd1 : ℝ := 6 * tameProdFactor k * M_invd * M₀
  let M_gc : ℝ := 24 * tameProdFactor k * M₀ * M₀ + 4 * tameProdFactor k * M₀ * M₀
  let M_gcd1 : ℝ := 24 * tameProdFactor k * M_invd * M₀ + 8 * tameProdFactor k * M₀ * M₀
  let M_raw : ℝ := 8 * M_chrd1 + 32 * tameProdFactor k * M_chr * M_chr +
    M_gcd1 + 4 * tameProdFactor k * M_chr * M_gc
  refine ⟨M_raw, by dsimp only [M_raw, M_gcd1, M_gc, M_chrd1, M_invd, M_chr]; positivity, ?_⟩
  intro N _ h W hh hW G G_inv dG P_f dP_f hG hGi hdG hPf hdPf α β
  have h3 : ∀ a b σ : Fin 4,
      TameGridBound h k W (fun m => dG m a b σ + dG m b a σ - dG m σ a b) (3 * M₀) (3 * M₀) :=
    fun a b σ => (((hdG a b σ).add hh.le (hdG b a σ)).sub hh.le (hdG σ a b)).mono hW
      (by linarith) (by linarith)
  have hchr : ∀ ρ a b : Fin 4,
      TameGridBound h k W (fun m => algChristoffel4 (G_inv m) (dG m) ρ a b) M_chr M_chr := by
    intro ρ a b
    dsimp only [algChristoffel4]
    have hs := (TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW
      fun σ _ => TameGridBound.mul_same hh hW (hGi ρ σ) (h3 a b σ)).const_mul hh.le (1 / 2 : ℝ)
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    exact hs.mono hW (by dsimp only [M_chr]; ring_nf; rfl) (by dsimp only [M_chr]; ring_nf; rfl)
  have hinvd : ∀ c ρ σ : Fin 4,
      TameGridBound h k W (fun m => algInvDeriv4 (G_inv m) (dG m) c ρ σ) M_invd M_invd := by
    intro c ρ σ
    dsimp only [algInvDeriv4]
    have hs := (TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun τ _ =>
      TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun κ _ =>
        TameGridBound.mul_same hh hW (TameGridBound.mul_same hh hW (hGi ρ τ) (hdG c τ κ))
          (hGi κ σ)).neg
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    exact hs.mono hW (by dsimp only [M_invd]; ring_nf; rfl) (by dsimp only [M_invd]; ring_nf; rfl)
  have hchrd1 : ∀ c ρ a b : Fin 4,
      TameGridBound h k W (fun m => algChristoffelDeriv1 (G_inv m) (dG m) c ρ a b)
        M_chrd1 M_chrd1 := by
    intro c ρ a b
    dsimp only [algChristoffelDeriv1]
    have hs := (TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW
      fun σ _ => TameGridBound.mul_same hh hW (hinvd c ρ σ) (h3 a b σ)).const_mul hh.le (1 / 2 : ℝ)
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    exact hs.mono hW (by dsimp only [M_chrd1]; ring_nf; rfl) (by dsimp only [M_chrd1]; ring_nf; rfl)
  have hgc : ∀ ν : Fin 4,
      TameGridBound h k W (fun m => algGaugeCovec4 (G m) (G_inv m) (dG m) (P_f m) ν)
        M_gc M_gc := by
    intro ν
    dsimp only [algGaugeCovec4]
    have hs1 := (TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun a _ =>
      TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun b _ =>
        TameGridBound.mul_same hh hW (hGi a b) (h3 a b ν)).const_mul hh.le (1 / 2 : ℝ)
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at hs1
    have hs2 := TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun lam _ =>
      TameGridBound.mul_same hh hW (hG ν lam) (hPf lam)
    have hcomb := hs1.sub hh.le hs2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hcomb
    exact hcomb.mono hW (by dsimp only [M_gc]; ring_nf; rfl) (by dsimp only [M_gc]; ring_nf; rfl)
  have hgcd1 : ∀ μ ν : Fin 4,
      TameGridBound h k W (fun m => algGaugeCovecDeriv1 (G m) (G_inv m) (dG m) (P_f m) (dP_f m) μ ν)
        M_gcd1 M_gcd1 := by
    intro μ ν
    dsimp only [algGaugeCovecDeriv1]
    have hs1 := (TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun a _ =>
      TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun b _ =>
        TameGridBound.mul_same hh hW (hinvd μ a b) (h3 a b ν)).const_mul hh.le (1 / 2 : ℝ)
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at hs1
    have hs2 := TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun lam _ =>
      (TameGridBound.mul_same hh hW (hdG μ ν lam) (hPf lam)).add hh.le
        (TameGridBound.mul_same hh hW (hG ν lam) (hdPf μ lam))
    have hcomb := hs1.sub hh.le hs2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hcomb
    exact hcomb.mono hW (by dsimp only [M_gcd1]; ring_nf; rfl) (by dsimp only [M_gcd1]; ring_nf; rfl)
  dsimp only [reducedRicciRawLower4]
  have ht1 := TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun μ _ =>
    (hchrd1 μ μ β α).sub hh.le (hchrd1 β μ μ α)
  have ht2 := TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun μ _ =>
    TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun κ _ =>
      (TameGridBound.mul_same hh hW (hchr μ μ κ) (hchr κ β α)).sub hh.le
        (TameGridBound.mul_same hh hW (hchr μ β κ) (hchr κ μ α))
  have ht3 := ((hgcd1 α β).add hh.le (hgcd1 β α)).const_mul hh.le (1 / 2 : ℝ)
  rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at ht3
  have ht4 := (TameGridBound.finset_sum (Finset.univ : Finset (Fin 4)) hh.le hW fun ρ _ =>
    TameGridBound.mul_same hh hW ((hchr ρ α β).add hh.le (hchr ρ β α)) (hgc ρ)).const_mul
      hh.le (1 / 2 : ℝ)
  rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at ht4
  have htot := ((ht1.add hh.le ht2).sub hh.le ht3).add hh.le ht4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at htot
  exact htot.mono hW (by dsimp only [M_raw]; ring_nf; rfl) (by dsimp only [M_raw]; ring_nf; rfl)

/-- Step 4: Uniform mesh-independent `TameGridBound` on all advection and source coefficients of
`gridWaveRHS`. -/
private lemma exists_tame_redWave_coeffs {P_box : ℝ} (hP_box : 0 < P_box)
    {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    (hP_per : ∀ (z : SpacetimePt4) (i : Fin 3) (lam : Fin 4),
      P (z + (2 * P_box) • basisE4 (spatialIdx4 i)) lam = P z lam)
    (T : ℝ) (k : ℕ) (B_w_sup : ℝ) :
    ∃ C_coeff : ℝ, 0 ≤ C_coeff ∧
      ∀ (N : ℕ) [NeZero N], ∀ s ∈ Icc (-T) T, ∀ w : GridWaveState N,
        (∀ m c, (w m c).IsSymm) →
        (∀ m, matL1Norm4 (w m 0 - etaMat4) ≤ 1 / 5) →
        gridWaveStateSupSum (2 * P_box / (N : ℝ)) (max 1 ((k + 1) / 2)) w ≤ B_w_sup →
        let h : ℝ := 2 * P_box / (N : ℝ)
        let W : ℝ := gridWaveStateSobolevSum h k w
        (∀ (i : Fin 3) (a b : Fin 5),
          gridSupNorm (gridFwdDiff h i (fun m => redWaveAk (w m 0) i a b)) ≤ C_coeff) ∧
        (∀ (i : Fin 3) (a b : Fin 5),
          TameGridBound h k W
            (fun m => ((redWaveA0 (w m 0))⁻¹ * redWaveAk (w m 0) i) a b) C_coeff C_coeff) ∧
        (∀ (c : Fin 5) (α β : Fin 4),
          TameGridBound h k W
            (fun m => ((redWaveA0 (w m 0))⁻¹.mulVec
              (fun d => redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m))
                (w m) d α β)) c)
            C_coeff C_coeff) := by
  obtain ⟨C_Ginv, hCG_nn, hGinv_all⟩ := exists_tame_inv_symG hP_box k B_w_sup
  obtain ⟨C_A, hCA_nn, hA_all⟩ := exists_tame_A0inv_and_Ak hP_box k B_w_sup
  have h1 : ∀ lam : Fin 4, ∃ B₁ : ℝ, 0 ≤ B₁ ∧
      ∀ (N : ℕ) [NeZero N], ∀ s ∈ Icc (-T) T,
        let h : ℝ := 2 * P_box / (N : ℝ)
        let u : Grid3 N → ℝ := gridSample3 P_box N (fun x => P (mkSpacetimePt4 s x) lam)
        gridDiffSupNorm h k u ≤ B₁ ∧
        gridSobolevNorm h k u ≤ (2 * P_box) ^ ((3 : ℝ) / 2) * B₁ :=
    fun lam => exists_uniform_periodic_slab_sample_bound hP_box (hP_cd lam)
      (fun z i => hP_per z i lam) T k
  choose B₁ hB₁_nn hB₁_bd using h1
  have h2 : ∀ (p : Fin 4 × Fin 4), ∃ B₂ : ℝ, 0 ≤ B₂ ∧
      ∀ (N : ℕ) [NeZero N], ∀ s ∈ Icc (-T) T,
        let h : ℝ := 2 * P_box / (N : ℝ)
        let u : Grid3 N → ℝ := gridSample3 P_box N
          (fun x => pderivE4 p.1 (fun q => P q p.2) (mkSpacetimePt4 s x))
        gridDiffSupNorm h k u ≤ B₂ ∧
        gridSobolevNorm h k u ≤ (2 * P_box) ^ ((3 : ℝ) / 2) * B₂ := by
    intro p
    have hdp_cd : ContDiff ℝ (⊤ : ℕ∞) (pderivE4 p.1 (fun q => P q p.2)) := by
      change ContDiff ℝ (⊤ : ℕ∞)
        (fun q => (ContinuousLinearMap.apply ℝ ℝ (basisE4 p.1))
          (fderiv ℝ (fun w => P w p.2) q))
      exact (ContinuousLinearMap.apply ℝ ℝ (basisE4 p.1)).contDiff.comp
        ((hP_cd p.2).fderiv_right (by simp))
    have hdp_per : ∀ (z : SpacetimePt4) (i : Fin 3),
        pderivE4 p.1 (fun q => P q p.2) (z + (2 * P_box) • basisE4 (spatialIdx4 i)) =
          pderivE4 p.1 (fun q => P q p.2) z :=
      fun z i => pderivE4_periodic_of_periodic (fun w => hP_per w i p.2) p.1 z
    exact exists_uniform_periodic_slab_sample_bound hP_box hdp_cd hdp_per T k
  choose B₂ hB₂_nn hB₂_bd using h2
  let B_P : ℝ := (1 + (2 * P_box) ^ ((3 : ℝ) / 2)) *
    ((∑ lam : Fin 4, B₁ lam) + ∑ p : Fin 4 × Fin 4, B₂ p)
  have hBP_nn : 0 ≤ B_P := by
    dsimp only [B_P]
    exact mul_nonneg (by positivity)
      (add_nonneg (Finset.sum_nonneg fun l _ => hB₁_nn l)
        (Finset.sum_nonneg fun p _ => hB₂_nn p))
  let M₀ : ℝ := 1 + max 0 B_w_sup + C_Ginv + C_A + B_P
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  obtain ⟨M_raw, hMraw_nn, hraw_poly⟩ := exists_tame_reducedRicciRawLower4_poly k M₀ hM₀_nn
  have hKp_nn : 0 ≤ tameProdFactor k := (tameProdFactor_pos k).le
  let M_Fsrc : ℝ := M₀ + 2 * M_raw
  let C_coeff : ℝ := C_A + 5 * (tameProdFactor k * C_A * C_A) +
    5 * (tameProdFactor k * C_A * M_Fsrc)
  refine ⟨C_coeff, by dsimp only [C_coeff, M_Fsrc]; positivity, ?_⟩
  intro N _ s hs w hw_sym hw_near hw_sup h W
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hW_nn : 0 ≤ W := gridWaveStateSobolevSum_nonneg h k w
  obtain ⟨_, hGinv_t⟩ := hGinv_all N w hw_sym hw_near hw_sup
  obtain ⟨hAk_d1, hAk_t, hA0i_t⟩ := hA_all N w hw_sym hw_near hw_sup
  let Ginv : Grid3 N → Matrix (Fin 4) (Fin 4) ℝ := fun m => (symPart4 (w m 0))⁻¹
  let A0inv : Grid3 N → Matrix (Fin 5) (Fin 5) ℝ := fun m => (redWaveA0 (w m 0))⁻¹
  have hGi_M0 : ∀ a b, TameGridBound h k W (fun m => Ginv m a b) M₀ M₀ :=
    fun a b => (hGinv_t a b).mono hW_nn
      (by dsimp only [M₀]; linarith [le_max_left 0 B_w_sup])
      (by dsimp only [M₀]; linarith [le_max_left 0 B_w_sup])
  have hA0i_CA : ∀ a b, TameGridBound h k W (fun m => A0inv m a b) C_A C_A := hA0i_t
  have hw_t : ∀ (c : Fin 5) (α β : Fin 4),
      TameGridBound h k W (fun m => w m c α β) M₀ M₀ := by
    intro c α β
    have htri : ∀ (F : Fin 5 → Fin 4 → Fin 4 → ℝ), (∀ p q r, 0 ≤ F p q r) →
        F c α β ≤ ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 4, F p q r := fun F hF =>
      le_trans (Finset.single_le_sum (f := fun r => F c α r) (fun r _ => hF c α r) (Finset.mem_univ β))
        (le_trans (Finset.single_le_sum (f := fun q => ∑ r, F c q r)
          (fun q _ => Finset.sum_nonneg fun r _ => hF c q r) (Finset.mem_univ α))
          (Finset.single_le_sum (f := fun p => ∑ q, ∑ r, F p q r)
            (fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ => hF p q r)
            (Finset.mem_univ c)))
    have hs_le : gridDiffSupNorm h ((k + 1) / 2) (fun m => w m c α β) ≤ M₀ := by
      have hs1 := gridDiffSupNorm_mono h (le_max_right 1 ((k + 1) / 2)) (fun m => w m c α β)
      have hs2 := htri (fun p q r => gridDiffSupNorm h (max 1 ((k + 1) / 2)) (fun m => w m p q r))
        (fun _ _ _ => gridDiffSupNorm_nonneg _ _ _)
      dsimp only [M₀]; linarith [le_trans hs1 (le_trans hs2 hw_sup), le_max_right 0 B_w_sup]
    have hh2_le : gridSobolevNorm h k (fun m => w m c α β) ≤ M₀ * (1 + W) := by
      have hl1 : gridSobolevNorm h k (fun m => w m c α β) ≤ W :=
        htri (fun p q r => gridSobolevNorm h k (fun m => w m p q r))
          (fun _ _ _ => gridSobolevNorm_nonneg _ _ _)
      have hge1 : 1 ≤ M₀ := by dsimp only [M₀]; linarith [le_max_left 0 B_w_sup]
      nlinarith [hl1, hge1, hW_nn]
    exact ⟨hM₀_nn, hM₀_nn, hs_le, hh2_le⟩
  have hG_M0 : ∀ a b, TameGridBound h k W (fun m => symPart4 (w m 0) a b) M₀ M₀ := by
    intro a b
    have hfn : (fun m => symPart4 (w m 0) a b) = fun m => w m 0 a b :=
      funext fun m => by rw [symPart4_eq_self (hw_sym m 0)]
    rw [hfn]; exact hw_t 0 a b
  have hdG_M0 : ∀ c a b, TameGridBound h k W (fun m => dGFromNode5 (w m) c a b) M₀ M₀ := by
    intro c a b
    by_cases hc0 : c = 0
    · subst hc0
      have hfn : (fun m => dGFromNode5 (w m) 0 a b) = fun m => w m 1 a b :=
        funext fun m => by rw [dGFromNode5_zero, symPart4_eq_self (hw_sym m 1)]
      rw [hfn]; exact hw_t 1 a b
    · let idx : Fin 3 := ⟨c.val - 1, by
        have h0 : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
        omega⟩
      have hc_eq : c = spatialIdx4 idx := by
        ext; dsimp only [spatialIdx4, idx]
        have h0 : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
        omega
      rw [hc_eq]
      have hfn : (fun m => dGFromNode5 (w m) (spatialIdx4 idx) a b) =
          fun m => w m (qSlotIdx5 idx) a b :=
        funext fun m => by rw [dGFromNode5_spatial, symPart4_eq_self (hw_sym m _)]
      rw [hfn]; exact hw_t (qSlotIdx5 idx) a b
  have hk_half : (k + 1) / 2 ≤ k := by omega
  have hPf_M0 : ∀ lam : Fin 4,
      TameGridBound h k W (fun m => P (mkSpacetimePt4 s (gridPoint3 P_box N m)) lam) M₀ M₀ := by
    intro lam
    have hbd := hB₁_bd lam N s hs
    have hle : B₁ lam ≤ (∑ l : Fin 4, B₁ l) + ∑ p : Fin 4 × Fin 4, B₂ p := by
      have h1' := Finset.single_le_sum (f := B₁) (fun l _ => hB₁_nn l) (Finset.mem_univ lam)
      linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hB₂_nn p]
    have hBP1 : B₁ lam ≤ B_P := by
      dsimp only [B_P]
      nlinarith [hB₁_nn lam, hle, Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * P_box) ((3 : ℝ) / 2)]
    have hBP2 : (2 * P_box) ^ ((3 : ℝ) / 2) * B₁ lam ≤ B_P := by
      have hm := mul_le_mul_of_nonneg_left hle
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * P_box) ((3 : ℝ) / 2))
      dsimp only [B_P]; linarith [hle, hB₁_nn lam]
    refine ⟨hM₀_nn, hM₀_nn, ?_, ?_⟩
    · exact le_trans (gridDiffSupNorm_mono h hk_half _)
        (le_trans hbd.1 (by dsimp only [M₀]; linarith [le_max_left 0 B_w_sup]))
    · have hl : gridSobolevNorm h k
          (fun m => P (mkSpacetimePt4 s (gridPoint3 P_box N m)) lam) ≤ M₀ :=
        le_trans hbd.2 (by dsimp only [M₀]; linarith [le_max_left 0 B_w_sup])
      nlinarith [hl, hW_nn]
  have hdPf_M0 : ∀ a lam : Fin 4,
      TameGridBound h k W
        (fun m => pderivE4 a (fun q => P q lam) (mkSpacetimePt4 s (gridPoint3 P_box N m))) M₀ M₀ := by
    intro a lam
    have hbd := hB₂_bd (a, lam) N s hs
    have hle : B₂ (a, lam) ≤ (∑ l : Fin 4, B₁ l) + ∑ p : Fin 4 × Fin 4, B₂ p := by
      have h1' := Finset.single_le_sum (f := B₂) (fun p _ => hB₂_nn p) (Finset.mem_univ (a, lam))
      linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hB₁_nn l]
    have hBP1 : B₂ (a, lam) ≤ B_P := by
      dsimp only [B_P]
      nlinarith [hB₂_nn (a, lam), hle, Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * P_box) ((3 : ℝ) / 2)]
    have hBP2 : (2 * P_box) ^ ((3 : ℝ) / 2) * B₂ (a, lam) ≤ B_P := by
      have hm := mul_le_mul_of_nonneg_left hle
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * P_box) ((3 : ℝ) / 2))
      dsimp only [B_P]; linarith [hle, hB₂_nn (a, lam)]
    refine ⟨hM₀_nn, hM₀_nn, ?_, ?_⟩
    · exact le_trans (gridDiffSupNorm_mono h hk_half _)
        (le_trans hbd.1 (by dsimp only [M₀]; linarith [le_max_left 0 B_w_sup]))
    · have hl : gridSobolevNorm h k
          (fun m => pderivE4 a (fun q => P q lam) (mkSpacetimePt4 s (gridPoint3 P_box N m))) ≤ M₀ :=
        le_trans hbd.2 (by dsimp only [M₀]; linarith [le_max_left 0 B_w_sup])
      nlinarith [hl, hW_nn]
  have hraw_t := hraw_poly hh_pos hW_nn
    (fun m => symPart4 (w m 0)) Ginv (fun m => dGFromNode5 (w m))
    (fun m => P (mkSpacetimePt4 s (gridPoint3 P_box N m)))
    (fun m a lam => pderivE4 a (fun q => P q lam) (mkSpacetimePt4 s (gridPoint3 P_box N m)))
    hG_M0 hGi_M0 hdG_M0 hPf_M0 hdPf_M0
  have hFsrc_t : ∀ (d : Fin 5) (α β : Fin 4),
      TameGridBound h k W
        (fun m => redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m) d α β)
        M_Fsrc M_Fsrc := by
    intro d α β
    by_cases hd0 : d = 0
    · subst hd0
      have hfn : (fun m => redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m) 0 α β) =
          fun m => w m 1 α β :=
        funext fun m => by
          dsimp only [redWaveNodeSource5, Matrix.of_apply]
          simp only [↓reduceIte]
          rw [symPart4_eq_self (hw_sym m 1)]
      rw [hfn]
      exact (hw_t 1 α β).mono hW_nn
        (by dsimp only [M_Fsrc]; linarith) (by dsimp only [M_Fsrc]; linarith)
    · by_cases hd1 : d = 1
      · subst hd1
        have hfn : (fun m => redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m) 1 α β) =
            fun m => (-1 : ℝ) * (reducedRicciRawLower4 (symPart4 (w m 0)) (Ginv m)
              (dGFromNode5 (w m)) (P (mkSpacetimePt4 s (gridPoint3 P_box N m)))
              (fun a lam => pderivE4 a (fun q => P q lam) (mkSpacetimePt4 s (gridPoint3 P_box N m))) α β +
            reducedRicciRawLower4 (symPart4 (w m 0)) (Ginv m)
              (dGFromNode5 (w m)) (P (mkSpacetimePt4 s (gridPoint3 P_box N m)))
              (fun a lam => pderivE4 a (fun q => P q lam) (mkSpacetimePt4 s (gridPoint3 P_box N m))) β α) := by
          funext m
          dsimp only [redWaveNodeSource5, reducedRicciSymLower4, Matrix.of_apply, Ginv]
          norm_num; ring
        rw [hfn]
        have hs := ((hraw_t α β).add hh_pos.le (hraw_t β α)).const_mul hh_pos.le (-1)
        rw [show |(-1 : ℝ)| = 1 by norm_num, one_mul] at hs
        exact hs.mono hW_nn
          (by dsimp only [M_Fsrc]; linarith) (by dsimp only [M_Fsrc]; linarith)
      · have hfn : (fun m => redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m) d α β) =
            fun _ => 0 := by
          funext m; dsimp only [redWaveNodeSource5, Matrix.of_apply]; simp [hd0, hd1]
        rw [hfn]
        exact (TameGridBound.zero h k hW_nn).mono hW_nn
          (by dsimp only [M_Fsrc]; linarith) (by dsimp only [M_Fsrc]; linarith)
  have hMF_nn : 0 ≤ M_Fsrc := by dsimp only [M_Fsrc]; positivity
  have hKCA_nn : 0 ≤ tameProdFactor k * C_A * C_A :=
    mul_nonneg (mul_nonneg hKp_nn hCA_nn) hCA_nn
  have hKMF_nn : 0 ≤ tameProdFactor k * C_A * M_Fsrc :=
    mul_nonneg (mul_nonneg hKp_nn hCA_nn) hMF_nn
  refine ⟨?_, ?_, ?_⟩
  · intro i a b
    exact le_trans (hAk_d1 i a b) (by dsimp only [C_coeff]; linarith)
  · intro i a b
    have hfn : (fun m => ((redWaveA0 (w m 0))⁻¹ * redWaveAk (w m 0) i) a b) =
        fun m => ∑ e : Fin 5, A0inv m a e * redWaveAk (w m 0) i e b := funext fun _ => rfl
    rw [hfn]
    have hs := TameGridBound.finset_sum (Finset.univ : Finset (Fin 5)) hh_pos.le hW_nn
      fun e _ => TameGridBound.mul_same hh_pos hW_nn (hA0i_CA a e) (hAk_t i e b)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    exact hs.mono hW_nn
      (by dsimp only [C_coeff]; linarith)
      (by dsimp only [C_coeff]; linarith)
  · intro c α β
    have hfn : (fun m => ((redWaveA0 (w m 0))⁻¹.mulVec
        (fun d => redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m) d α β)) c) =
        fun m => ∑ d : Fin 5, A0inv m c d *
          redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m) d α β :=
      funext fun _ => rfl
    rw [hfn]
    have hs := TameGridBound.finset_sum (Finset.univ : Finset (Fin 5)) hh_pos.le hW_nn
      fun d _ => TameGridBound.mul_same hh_pos hW_nn (hA0i_CA c d) (hFsrc_t d α β)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    exact hs.mono hW_nn
      (by dsimp only [C_coeff]; linarith)
      (by dsimp only [C_coeff]; linarith)

/-- 1D derivative of `t ↦ (M t)⁻¹` and `t ↦ redWaveA0 (M t)` along a differentiable `4 × 4`
symmetric matrix curve `M : ℝ → Matrix (Fin 4) (Fin 4) ℝ` near `etaMat4`. -/
private lemma hasDerivAt_redWaveA0_of_near {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {M' : Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ}
    (hsym : ∀ t : ℝ, (M t).IsSymm)
    (hnear : matL1Norm4 (M s - etaMat4) ≤ 1 / 5)
    (hdM : ∀ α β : Fin 4, HasDerivAt (fun t => M t α β) (M' α β) s)
    {B_p : ℝ} (hBp_nn : 0 ≤ B_p) (hM'_bd : ∀ α β : Fin 4, |M' α β| ≤ B_p) :
    ∃ A0' : Matrix (Fin 5) (Fin 5) ℝ,
      (∀ a b : Fin 5, HasDerivAt (fun t => redWaveA0 (M t) a b) (A0' a b) s) ∧
      (∀ a b : Fin 5, |A0' a b| ≤ 25 * B_p) := by
  have hunit : IsUnit (M s).det := (near_etaMat4_invertible_and_inv_bound hnear).1
  have hdet_ne : (M s).det ≠ 0 := hunit.ne_zero
  have hdet_diff : ∀ (A : ℝ → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i j : Fin 4, DifferentiableAt ℝ (fun t => A t i j) s) →
      DifferentiableAt ℝ (fun t => (A t).det) s := by
    intro A hA
    have hfn : (fun t => (A t).det) =
        fun t => ∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, A t (σ i) i := by
      funext t; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hfn]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_mul ?_ _
    have hprod : ∀ (S : Finset (Fin 4)),
        DifferentiableAt ℝ (fun t => ∏ i ∈ S, A t (σ i) i) s := by
      intro S; induction S using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | @insert i S hi ih =>
          simp_rw [Finset.prod_insert hi]
          exact (hA (σ i) i).fun_mul ih
    exact hprod Finset.univ
  have hM_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun t => M t i j) s :=
    fun i j => (hdM i j).differentiableAt
  have hdetM_diff : DifferentiableAt ℝ (fun t => (M t).det) s := hdet_diff M hM_diff
  have hinv_diff : ∀ ρ σ : Fin 4, DifferentiableAt ℝ (fun t => (M t)⁻¹ ρ σ) s := by
    intro ρ σ
    have hfn : (fun t => (M t)⁻¹ ρ σ) =
        fun t => ((M t).det)⁻¹ * ((M t).updateRow σ (Pi.single ρ 1)).det := by
      funext t
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
        Matrix.adjugate_apply]
    rw [hfn]
    refine (hdetM_diff.inv hdet_ne).fun_mul (hdet_diff _ fun i j => ?_)
    by_cases hi : i = σ
    · simp [Matrix.updateRow_apply, hi, differentiableAt_const]
    · simp [Matrix.updateRow_apply, hi, hM_diff i j]
  have hinv_deriv : ∀ ρ σ : Fin 4,
      HasDerivAt (fun t => (M t)⁻¹ ρ σ)
        (- ∑ τ : Fin 4, ∑ κ : Fin 4, (M s)⁻¹ ρ τ * M' τ κ * (M s)⁻¹ κ σ) s := by
    intro ρ σ
    have hev_unit : ∀ᶠ t in nhds s, IsUnit (M t).det := by
      have hopen : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne
      filter_upwards [hdetM_diff.continuousAt.preimage_mem_nhds (hopen.mem_nhds hdet_ne)] with t ht
      exact isUnit_iff_ne_zero.mpr ht
    have hprod0 : ∀ τ : Fin 4,
        ∑ κ : Fin 4,
          (M' τ κ * (M s)⁻¹ κ σ + M s τ κ * deriv (fun t => (M t)⁻¹ κ σ) s) = 0 := by
      intro τ
      have hd_sum : HasDerivAt (fun t => ∑ κ : Fin 4, M t τ κ * (M t)⁻¹ κ σ)
          (∑ κ : Fin 4, (M' τ κ * (M s)⁻¹ κ σ + M s τ κ * deriv (fun t => (M t)⁻¹ κ σ) s)) s :=
        HasDerivAt.fun_sum fun κ _ => (hdM τ κ).mul (hinv_diff κ σ).hasDerivAt
      have hev_const : (fun t => ∑ κ : Fin 4, M t τ κ * (M t)⁻¹ κ σ) =ᶠ[nhds s]
          fun _ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) τ σ) := by
        filter_upwards [hev_unit] with t ht
        have hm := Matrix.mul_nonsing_inv (M t) ht
        simpa [Matrix.mul_apply] using congrFun (congrFun hm τ) σ
      have hd_const : HasDerivAt (fun t => ∑ κ : Fin 4, M t τ κ * (M t)⁻¹ κ σ) 0 s :=
        (hasDerivAt_const s ((1 : Matrix (Fin 4) (Fin 4) ℝ) τ σ)).congr_of_eventuallyEq hev_const
      exact hd_sum.unique hd_const
    have hsum0 : ∑ τ : Fin 4, (M s)⁻¹ ρ τ *
        (∑ κ : Fin 4, (M' τ κ * (M s)⁻¹ κ σ + M s τ κ * deriv (fun t => (M t)⁻¹ κ σ) s)) = 0 := by
      simp_rw [hprod0, mul_zero, Finset.sum_const_zero]
    have hdelta : ∀ κ : Fin 4, (∑ τ : Fin 4, (M s)⁻¹ ρ τ * M s τ κ) = if ρ = κ then 1 else 0 :=
      fun κ => by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (Matrix.nonsing_inv_mul (M s) hunit) ρ) κ
    have hsplit :
        ∑ τ : Fin 4, (M s)⁻¹ ρ τ *
          (∑ κ : Fin 4, (M' τ κ * (M s)⁻¹ κ σ + M s τ κ * deriv (fun t => (M t)⁻¹ κ σ) s)) =
        (∑ τ : Fin 4, ∑ κ : Fin 4, (M s)⁻¹ ρ τ * M' τ κ * (M s)⁻¹ κ σ) +
        deriv (fun t => (M t)⁻¹ ρ σ) s := by
      calc ∑ τ : Fin 4, (M s)⁻¹ ρ τ *
            (∑ κ : Fin 4, (M' τ κ * (M s)⁻¹ κ σ + M s τ κ * deriv (fun t => (M t)⁻¹ κ σ) s))
          = (∑ τ : Fin 4, ∑ κ : Fin 4, (M s)⁻¹ ρ τ * M' τ κ * (M s)⁻¹ κ σ) +
            ∑ κ : Fin 4, (∑ τ : Fin 4, (M s)⁻¹ ρ τ * M s τ κ) *
              deriv (fun t => (M t)⁻¹ κ σ) s := by
            simp only [Fin.sum_univ_four]; ring
        _ = (∑ τ : Fin 4, ∑ κ : Fin 4, (M s)⁻¹ ρ τ * M' τ κ * (M s)⁻¹ κ σ) +
            deriv (fun t => (M t)⁻¹ ρ σ) s := by
            congr 1; simp_rw [hdelta]; simp
    have hder_eq : deriv (fun t => (M t)⁻¹ ρ σ) s =
        - ∑ τ : Fin 4, ∑ κ : Fin 4, (M s)⁻¹ ρ τ * M' τ κ * (M s)⁻¹ κ σ := by
      linarith [hsum0, hsplit]
    rw [← hder_eq]
    exact (hinv_diff ρ σ).hasDerivAt
  have hMinv_bd : ∀ a b : Fin 4, |(M s)⁻¹ a b| ≤ 5 / 4 := by
    intro a b
    have hl1 := (near_etaMat4_invertible_and_inv_bound hnear).2.2
    have h1 : |(M s)⁻¹ a b - etaMat4 a b| ≤ 1 / 4 := by
      have ha := abs_entry_le_matL1Norm4 ((M s)⁻¹ - etaMat4) a b
      rw [Matrix.sub_apply] at ha
      linarith [ha, hl1, hnear]
    have heta : |etaMat4 a b| ≤ 1 := by
      dsimp only [etaMat4, minkowskiMetric4]; fin_cases a <;> fin_cases b <;> norm_num
    have htri : |(M s)⁻¹ a b| ≤ |etaMat4 a b| + |(M s)⁻¹ a b - etaMat4 a b| := by
      have heq : (M s)⁻¹ a b = etaMat4 a b + ((M s)⁻¹ a b - etaMat4 a b) := by ring
      (conv_lhs => rw [heq]); exact abs_add_le _ _
    linarith
  let invD : Fin 4 → Fin 4 → ℝ :=
    fun ρ σ => - ∑ τ : Fin 4, ∑ κ : Fin 4, (M s)⁻¹ ρ τ * M' τ κ * (M s)⁻¹ κ σ
  have hinvD_bd : ∀ ρ σ : Fin 4, |invD ρ σ| ≤ 25 * B_p := by
    intro ρ σ
    dsimp only [invD]
    rw [abs_neg]
    calc |∑ τ : Fin 4, ∑ κ : Fin 4, (M s)⁻¹ ρ τ * M' τ κ * (M s)⁻¹ κ σ|
        ≤ ∑ τ : Fin 4, ∑ κ : Fin 4, |(M s)⁻¹ ρ τ * M' τ κ * (M s)⁻¹ κ σ| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun τ _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _τ : Fin 4, ∑ _κ : Fin 4, ((5 / 4 : ℝ) * B_p * (5 / 4)) := by
          refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun κ _ => ?_
          rw [abs_mul, abs_mul]
          have h12 := mul_le_mul (hMinv_bd ρ τ) (hM'_bd τ κ) (abs_nonneg _) (by norm_num)
          exact mul_le_mul h12 (hMinv_bd κ σ) (abs_nonneg _) (by positivity)
      _ = 25 * B_p := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  let A0' : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun a b =>
    if a = 0 ∧ b = 0 then 0
    else if a = 1 ∧ b = 1 then - invD 0 0
    else if ha : 2 ≤ a.val then
      if hb : 2 ≤ b.val then
        invD (spatialIdx4 ⟨a.val - 2, by omega⟩) (spatialIdx4 ⟨b.val - 2, by omega⟩)
      else 0
    else 0
  refine ⟨A0', fun a b => ?_, fun a b => ?_⟩
  · have hfn_sym : ∀ t : ℝ, symPart4 (M t) = M t := fun t => symPart4_eq_self (hsym t)
    dsimp only [A0', Matrix.of_apply]
    by_cases h00 : a = 0 ∧ b = 0
    · have hfn : (fun t => redWaveA0 (M t) a b) = fun _ => 1 := by
        funext t; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00.1, h00.2]
      rw [hfn]; simp [h00.1, h00.2]; exact hasDerivAt_const s 1
    · by_cases h11 : a = 1 ∧ b = 1
      · have hfn : (fun t => redWaveA0 (M t) a b) = fun t => - (M t)⁻¹ 0 0 := by
          funext t; dsimp only [redWaveA0, Matrix.of_apply]; rw [hfn_sym t]; simp [h11.1, h11.2]
        rw [hfn]; simp [h11.1, h11.2]; exact (hinv_deriv 0 0).neg
      · by_cases ha2 : 2 ≤ a.val
        · by_cases hb2 : 2 ≤ b.val
          · have hfn : (fun t => redWaveA0 (M t) a b) =
                fun t => (M t)⁻¹ (spatialIdx4 ⟨a.val - 2, by omega⟩)
                  (spatialIdx4 ⟨b.val - 2, by omega⟩) := by
              funext t; dsimp only [redWaveA0, Matrix.of_apply]; rw [hfn_sym t]
              simp [h00, h11, ha2, hb2]
            rw [hfn]; simp [h00, h11, ha2, hb2]; exact hinv_deriv _ _
          · have hfn : (fun t => redWaveA0 (M t) a b) = fun _ => 0 := by
              funext t; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2, hb2]
            rw [hfn]; simp [h00, h11, ha2, hb2]; exact hasDerivAt_const s 0
        · have hfn : (fun t => redWaveA0 (M t) a b) = fun _ => 0 := by
            funext t; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2]
          rw [hfn]; simp [h00, h11, ha2]; exact hasDerivAt_const s 0
  · dsimp only [A0', Matrix.of_apply]
    split_ifs
    · simp [hBp_nn]
    · rw [abs_neg]; exact hinvD_bd 0 0
    · exact hinvD_bd _ _
    · simp [hBp_nn]
    · simp [hBp_nn]

/-- Time differentiation commutes with `gridIterFwdDiff`. -/
private lemma hasDerivAt_gridIterFwdDiff {N : ℕ} (h : ℝ) (γ : List (Fin 3))
    {u : ℝ → Grid3 N → ℝ} {u' : Grid3 N → ℝ} {s : ℝ}
    (hdu : ∀ m : Grid3 N, HasDerivAt (fun t => u t m) (u' m) s) :
    ∀ m : Grid3 N,
      HasDerivAt (fun t => gridIterFwdDiff h γ (u t) m) (gridIterFwdDiff h γ u' m) s := by
  induction γ with
  | nil => exact hdu
  | cons i γ ih =>
      intro m
      dsimp only [gridIterFwdDiff, gridFwdDiff]
      exact ((ih (m + gridBasis3 N i)).sub (ih m)).div_const h

/-- Step A of single-mode energy estimate: time derivative of the discrete `A0` quadratic form
and algebraic decomposition into `A0'` term, principal `Ak` advection term, and remainder `R_rem`. -/
private lemma single_mode_quad_deriv_decomp {N : ℕ} [NeZero N] {h : ℝ}
    (γ : List (Fin 3)) {s : ℝ}
    (u : ℝ → Fin 5 → Grid3 N → ℝ) (u' : Fin 5 → Grid3 N → ℝ)
    (A0 : ℝ → Grid3 N → Matrix (Fin 5) (Fin 5) ℝ)
    (A0' : Grid3 N → Matrix (Fin 5) (Fin 5) ℝ)
    (Ak : Fin 3 → Grid3 N → Matrix (Fin 5) (Fin 5) ℝ)
    (B_mat : Fin 3 → Grid3 N → Matrix (Fin 5) (Fin 5) ℝ)
    (F_til : Fin 5 → Grid3 N → ℝ)
    (hdu : ∀ (c : Fin 5) (m : Grid3 N), HasDerivAt (fun t => u t c m) (u' c m) s)
    (hA0_sym : ∀ m : Grid3 N, (A0 s m).IsSymm)
    (hA0'_deriv : ∀ (m : Grid3 N) (a b : Fin 5), HasDerivAt (fun t => A0 t m a b) (A0' m a b) s)
    (hu'_eq : ∀ (c : Fin 5) (n : Grid3 N),
      u' c n = - (∑ i : Fin 3, ∑ d : Fin 5, B_mat i n c d * gridCenDiff h i (u s d) n) + F_til c n)
    (hA0_B : ∀ (i : Fin 3) (m : Grid3 N) (vec : Fin 5 → ℝ),
      (A0 s m).mulVec ((B_mat i m).mulVec vec) = (Ak i m).mulVec vec) :
    let v : Grid3 N → Fin 5 → ℝ := fun m c => gridIterFwdDiff h γ (u s c) m
    let R_rem : Fin 5 → Grid3 N → ℝ := fun c m =>
      - (∑ i : Fin 3, ∑ d : Fin 5,
          (gridIterFwdDiff h γ
            (fun n => B_mat i n c d * gridCenDiff h i (u s d) n) m -
           B_mat i m c d * gridCenDiff h i (fun n => v n d) m)) +
      gridIterFwdDiff h γ (F_til c) m
    HasDerivAt (fun t =>
      h ^ 3 * ∑ m : Grid3 N,
        let vt : Fin 5 → ℝ := fun c => gridIterFwdDiff h γ (u t c) m
        dotProduct vt ((A0 t m).mulVec vt))
      ((h ^ 3 * ∑ m : Grid3 N, ∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b) -
       2 * (h ^ 3 * ∑ m : Grid3 N, ∑ i : Fin 3,
         dotProduct (v m) ((Ak i m).mulVec (fun d => gridCenDiff h i (fun n => v n d) m))) +
       2 * (h ^ 3 * ∑ m : Grid3 N,
         dotProduct (v m) ((A0 s m).mulVec (fun c => R_rem c m)))) s := by
  intro v R_rem
  let v' : Grid3 N → Fin 5 → ℝ := fun m c => gridIterFwdDiff h γ (u' c) m
  have hdv : ∀ (m : Grid3 N) (c : Fin 5),
      HasDerivAt (fun t => gridIterFwdDiff h γ (u t c) m) (v' m c) s :=
    fun m c => hasDerivAt_gridIterFwdDiff h γ (hdu c) m
  have hnode : ∀ m : Grid3 N,
      HasDerivAt (fun t =>
        let vt : Fin 5 → ℝ := fun c => gridIterFwdDiff h γ (u t c) m
        dotProduct vt ((A0 t m).mulVec vt))
        ((∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b) +
         2 * dotProduct (v m) ((A0 s m).mulVec (v' m))) s := by
    intro m
    have hfn_q : (fun t =>
        let vt : Fin 5 → ℝ := fun c => gridIterFwdDiff h γ (u t c) m
        dotProduct vt ((A0 t m).mulVec vt)) =
        fun t => ∑ a : Fin 5, ∑ b : Fin 5,
          gridIterFwdDiff h γ (u t a) m * A0 t m a b * gridIterFwdDiff h γ (u t b) m := by
      funext t; dsimp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hfn_q]
    have hd_raw : HasDerivAt (fun t => ∑ a : Fin 5, ∑ b : Fin 5,
        gridIterFwdDiff h γ (u t a) m * A0 t m a b * gridIterFwdDiff h γ (u t b) m)
        (∑ a : Fin 5, ∑ b : Fin 5,
          ((v' m a * A0 s m a b + v m a * A0' m a b) * v m b +
           (v m a * A0 s m a b) * v' m b)) s :=
      HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
        ((hdv m a).mul (hA0'_deriv m a b)).mul (hdv m b)
    have hsym_m := hA0_sym m
    have halg :
        (∑ a : Fin 5, ∑ b : Fin 5,
          ((v' m a * A0 s m a b + v m a * A0' m a b) * v m b +
           (v m a * A0 s m a b) * v' m b)) =
        (∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b) +
         2 * dotProduct (v m) ((A0 s m).mulVec (v' m)) := by
      dsimp only [dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_five,
        hsym_m.apply 0 1, hsym_m.apply 0 2, hsym_m.apply 0 3, hsym_m.apply 0 4,
        hsym_m.apply 1 2, hsym_m.apply 1 3, hsym_m.apply 1 4,
        hsym_m.apply 2 3, hsym_m.apply 2 4, hsym_m.apply 3 4]
      ring
    rwa [halg] at hd_raw
  have hv'_decomp : ∀ (m : Grid3 N) (c : Fin 5),
      v' m c = - (∑ i : Fin 3, ((B_mat i m).mulVec
        (fun d => gridCenDiff h i (fun n => v n d) m)) c) + R_rem c m := by
    intro m c
    have hu'_c : u' c = fun n =>
        - (∑ i : Fin 3, ∑ d : Fin 5, B_mat i n c d * gridCenDiff h i (u s d) n) + F_til c n :=
      funext (hu'_eq c)
    have h1 : v' m c =
        - gridIterFwdDiff h γ
            (fun n => ∑ i : Fin 3, ∑ d : Fin 5, B_mat i n c d * gridCenDiff h i (u s d) n) m +
          gridIterFwdDiff h γ (F_til c) m := by
      dsimp only [v']
      rw [hu'_c, congrFun (gridIterFwdDiff_add h γ _ _) m, congrFun (gridIterFwdDiff_neg h γ _) m]
    have h2 : gridIterFwdDiff h γ
        (fun n => ∑ i : Fin 3, ∑ d : Fin 5, B_mat i n c d * gridCenDiff h i (u s d) n) m =
        ∑ i : Fin 3, ∑ d : Fin 5,
          gridIterFwdDiff h γ (fun n => B_mat i n c d * gridCenDiff h i (u s d) n) m := by
      rw [congrFun (gridIterFwdDiff_finset_sum Finset.univ h γ _) m]
      exact Finset.sum_congr rfl fun i _ =>
        congrFun (gridIterFwdDiff_finset_sum Finset.univ h γ _) m
    rw [h1, h2]
    dsimp only [R_rem, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_sub_distrib]
    ring
  have hdot_split : ∀ m : Grid3 N,
      dotProduct (v m) ((A0 s m).mulVec (v' m)) =
        - (∑ i : Fin 3, dotProduct (v m) ((Ak i m).mulVec
            (fun d => gridCenDiff h i (fun n => v n d) m))) +
        dotProduct (v m) ((A0 s m).mulVec (fun c => R_rem c m)) := by
    intro m
    have hv'_m : v' m =
        (fun c => - ∑ i : Fin 3, ((B_mat i m).mulVec
          (fun d => gridCenDiff h i (fun n => v n d) m)) c) +
        (fun c => R_rem c m) := funext (hv'_decomp m)
    rw [hv'_m, Matrix.mulVec_add, dotProduct_add]
    congr 1
    have hneg_vec : (fun c => - ∑ i : Fin 3, ((B_mat i m).mulVec
        (fun d => gridCenDiff h i (fun n => v n d) m)) c) =
        - ∑ i : Fin 3, (B_mat i m).mulVec (fun d => gridCenDiff h i (fun n => v n d) m) := by
      ext c; simp
    rw [hneg_vec, Matrix.mulVec_neg, dotProduct_neg]
    congr 1
    have hsum_mv : (A0 s m).mulVec
        (∑ i : Fin 3, (B_mat i m).mulVec (fun d => gridCenDiff h i (fun n => v n d) m)) =
        ∑ i : Fin 3, (Ak i m).mulVec
          (fun d => gridCenDiff h i (fun n => v n d) m) := by
      simp only [Fin.sum_univ_three, Matrix.mulVec_add, hA0_B]
    rw [hsum_mv]
    simp only [Fin.sum_univ_three, dotProduct_add]
  have hsum_d := (HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) => hnode m).const_mul (h ^ 3)
  have hT'_eq : h ^ 3 * ∑ m : Grid3 N,
      ((∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b) +
       2 * dotProduct (v m) ((A0 s m).mulVec (v' m))) =
      (h ^ 3 * ∑ m : Grid3 N, ∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b) -
      2 * (h ^ 3 * ∑ m : Grid3 N, ∑ i : Fin 3,
        dotProduct (v m) ((Ak i m).mulVec (fun d => gridCenDiff h i (fun n => v n d) m))) +
      2 * (h ^ 3 * ∑ m : Grid3 N,
        dotProduct (v m) ((A0 s m).mulVec (fun c => R_rem c m))) := by
    have hpt_eq : ∀ m : Grid3 N,
        ((∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b) +
         2 * dotProduct (v m) ((A0 s m).mulVec (v' m))) =
        (∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b) +
        ((- (2 * ∑ i : Fin 3,
              dotProduct (v m) ((Ak i m).mulVec (fun d => gridCenDiff h i (fun n => v n d) m)))) +
         (2 * dotProduct (v m) ((A0 s m).mulVec (fun c => R_rem c m)))) := by
      intro m; rw [hdot_split m]; ring
    simp_rw [hpt_eq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rwa [hT'_eq] at hsum_d

/-- Step B of single-mode energy estimate: tame `L²_h` bound on the advection commutator plus
differentiated source remainder `R_rem`. -/
private lemma single_mode_rem_l2_bound {N : ℕ} [NeZero N]
    {h W B_pos C_coeff : ℝ} (hh_pos : 0 < h) (hW_nn : 0 ≤ W)
    (_hBp_nn : 0 ≤ B_pos) (hCc_nn : 0 ≤ C_coeff)
    (k : ℕ) {γ : List (Fin 3)} (hγ : γ ∈ multiIndicesUpTo3 k)
    (u_s : Fin 5 → Grid3 N → ℝ)
    (B_mat : Fin 3 → Grid3 N → Matrix (Fin 5) (Fin 5) ℝ)
    (F_til : Fin 5 → Grid3 N → ℝ)
    (hB_t : ∀ (i : Fin 3) (a b : Fin 5), TameGridBound h k W (fun m => B_mat i m a b) C_coeff C_coeff)
    (hFt_t : ∀ c : Fin 5, TameGridBound h k W (F_til c) C_coeff C_coeff)
    (hu_h2 : ∀ d : Fin 5, gridSobolevNorm h k (u_s d) ≤ W)
    (hu_sp : ∀ d : Fin 5, gridDiffSupNorm h ((k + 1) / 2) (u_s d) ≤ B_pos)
    (c : Fin 5) :
    let L_rhs : ℝ := 15 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) * C_coeff * (1 + B_pos) + C_coeff
    gridL2Norm h (fun m =>
      - (∑ i : Fin 3, ∑ d : Fin 5,
          (gridIterFwdDiff h γ
            (fun n => B_mat i n c d * gridCenDiff h i (u_s d) n) m -
           B_mat i m c d * gridCenDiff h i (gridIterFwdDiff h γ (u_s d)) m)) +
      gridIterFwdDiff h γ (F_til c) m) ≤ L_rhs * (1 + W) := by
  intro L_rhs
  let C_comm_k : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k
  have hCck_nn : 0 ≤ C_comm_k := by dsimp only [C_comm_k]; positivity
  have hlen_γ : γ.length ≤ k := mem_multiIndicesUpTo3_iff.mp hγ
  let comm_term : Fin 3 → Fin 5 → Grid3 N → ℝ := fun i d m =>
    gridIterFwdDiff h γ (fun n => B_mat i n c d * gridCenDiff h i (u_s d) n) m -
    B_mat i m c d * gridCenDiff h i (gridIterFwdDiff h γ (u_s d)) m
  have hsingle : ∀ (i : Fin 3) (d : Fin 5),
      gridL2Norm h (comm_term i d) ≤ C_comm_k * (C_coeff * (1 + B_pos) * (1 + W)) := by
    intro i d
    have hcm := gridCommutator_cenDiff_tame hh_pos hlen_γ i (fun n => B_mat i n c d) (u_s d)
    have hBt := hB_t i c d
    have hm1 := mul_le_mul hBt.sup_le (hu_h2 d) (gridSobolevNorm_nonneg _ _ _) hCc_nn
    have hm2 := mul_le_mul hBt.h2_le (hu_sp d) (gridDiffSupNorm_nonneg _ _ _)
      (mul_nonneg hCc_nn (by linarith))
    have halg : C_coeff * W + C_coeff * (1 + W) * B_pos ≤ C_coeff * (1 + B_pos) * (1 + W) := by
      have hsub : C_coeff * (1 + B_pos) * (1 + W) -
          (C_coeff * W + C_coeff * (1 + W) * B_pos) = C_coeff := by ring
      linarith
    have hpair :
        gridDiffSupNorm h ((k + 1) / 2) (fun n => B_mat i n c d) * gridSobolevNorm h k (u_s d) +
        gridSobolevNorm h k (fun n => B_mat i n c d) * gridDiffSupNorm h ((k + 1) / 2) (u_s d) ≤
        C_coeff * (1 + B_pos) * (1 + W) := by linarith
    exact le_trans hcm (mul_le_mul_of_nonneg_left hpair hCck_nn)
  have hcomm_sum :
      gridL2Norm h (fun m => - ∑ i : Fin 3, ∑ d : Fin 5, comm_term i d m) ≤
      15 * C_comm_k * C_coeff * (1 + B_pos) * (1 + W) := by
    have hneg_eq : gridL2Norm h (fun m => - ∑ i : Fin 3, ∑ d : Fin 5, comm_term i d m) =
        gridL2Norm h (fun m => ∑ i : Fin 3, ∑ d : Fin 5, comm_term i d m) := by
      dsimp only [gridL2Norm, gridL2Sq]; simp only [neg_sq]
    rw [hneg_eq]
    calc gridL2Norm h (fun m => ∑ i : Fin 3, ∑ d : Fin 5, comm_term i d m)
        ≤ ∑ i : Fin 3, gridL2Norm h (fun m => ∑ d : Fin 5, comm_term i d m) :=
          gridL2Norm_finset_sum_le Finset.univ hh_pos.le
            (fun i m => ∑ d : Fin 5, comm_term i d m)
      _ ≤ ∑ i : Fin 3, ∑ d : Fin 5, gridL2Norm h (comm_term i d) :=
          Finset.sum_le_sum fun i _ =>
            gridL2Norm_finset_sum_le Finset.univ hh_pos.le (fun d => comm_term i d)
      _ ≤ ∑ _i : Fin 3, ∑ _d : Fin 5, (C_comm_k * (C_coeff * (1 + B_pos) * (1 + W))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hsingle i d
      _ = 15 * C_comm_k * C_coeff * (1 + B_pos) * (1 + W) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hF_l2 : gridL2Norm h (gridIterFwdDiff h γ (F_til c)) ≤ C_coeff * (1 + W) :=
    le_trans
      (Finset.single_le_sum (f := fun β => gridL2Norm h (gridIterFwdDiff h β (F_til c)))
        (fun _ _ => gridL2Norm_nonneg h _) hγ)
      (hFt_t c).h2_le
  calc gridL2Norm h (fun m => - (∑ i : Fin 3, ∑ d : Fin 5, comm_term i d m) +
          gridIterFwdDiff h γ (F_til c) m)
      ≤ gridL2Norm h (fun m => - ∑ i : Fin 3, ∑ d : Fin 5, comm_term i d m) +
        gridL2Norm h (gridIterFwdDiff h γ (F_til c)) :=
        gridL2Norm_add_le hh_pos.le _ _
    _ ≤ 15 * C_comm_k * C_coeff * (1 + B_pos) * (1 + W) + C_coeff * (1 + W) :=
        add_le_add hcomm_sum hF_l2
    _ = L_rhs * (1 + W) := by dsimp only [L_rhs, C_comm_k]; ring

/-- Single-multi-index energy quadratic-form derivative and commutator/sum-by-parts bound
with opaque `A0'`, `B_mat`, and `F_til`. -/
private lemma gridWaveEnergy_single_mode_deriv_bound {N : ℕ} [NeZero N]
    {h W B_pos C_coeff : ℝ} (hh_pos : 0 < h) (hW_nn : 0 ≤ W)
    (hBp_nn : 0 ≤ B_pos) (hCc_nn : 0 ≤ C_coeff)
    (k : ℕ) {γ : List (Fin 3)} (hγ : γ ∈ multiIndicesUpTo3 k)
    {s : ℝ} (u : ℝ → Fin 5 → Grid3 N → ℝ) (u' : Fin 5 → Grid3 N → ℝ)
    (A0 : ℝ → Grid3 N → Matrix (Fin 5) (Fin 5) ℝ)
    (A0' : Grid3 N → Matrix (Fin 5) (Fin 5) ℝ)
    (Ak : Fin 3 → Grid3 N → Matrix (Fin 5) (Fin 5) ℝ)
    (B_mat : Fin 3 → Grid3 N → Matrix (Fin 5) (Fin 5) ℝ)
    (F_til : Fin 5 → Grid3 N → ℝ)
    (hdu : ∀ (c : Fin 5) (m : Grid3 N), HasDerivAt (fun t => u t c m) (u' c m) s)
    (hA0_sym : ∀ m : Grid3 N, (A0 s m).IsSymm)
    (hA0_bd : ∀ (m : Grid3 N) (a c : Fin 5), |A0 s m a c| ≤ 5 / 4)
    (hA0'_deriv : ∀ (m : Grid3 N) (a b : Fin 5), HasDerivAt (fun t => A0 t m a b) (A0' m a b) s)
    (hA0'_bd : ∀ (m : Grid3 N) (a b : Fin 5), |A0' m a b| ≤ 25 * B_pos)
    (hAk_sym : ∀ (i : Fin 3) (m : Grid3 N), (Ak i m).IsSymm)
    (hAk_d1 : ∀ (i : Fin 3) (a b : Fin 5), gridSupNorm (gridFwdDiff h i (fun n => Ak i n a b)) ≤ C_coeff)
    (hB_t : ∀ (i : Fin 3) (a b : Fin 5), TameGridBound h k W (fun m => B_mat i m a b) C_coeff C_coeff)
    (hFt_t : ∀ c : Fin 5, TameGridBound h k W (F_til c) C_coeff C_coeff)
    (hu_h2 : ∀ d : Fin 5, gridSobolevNorm h k (u s d) ≤ W)
    (hu_sp : ∀ d : Fin 5, gridDiffSupNorm h ((k + 1) / 2) (u s d) ≤ B_pos)
    (hu'_eq : ∀ (c : Fin 5) (n : Grid3 N),
      u' c n = - (∑ i : Fin 3, ∑ d : Fin 5, B_mat i n c d * gridCenDiff h i (u s d) n) + F_til c n)
    (hA0_B : ∀ (i : Fin 3) (m : Grid3 N) (vec : Fin 5 → ℝ),
      (A0 s m).mulVec ((B_mat i m).mulVec vec) = (Ak i m).mulVec vec) :
    let L_rhs : ℝ := 15 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) * C_coeff * (1 + B_pos) + C_coeff
    ∃ T' : ℝ,
      HasDerivAt (fun t =>
        h ^ 3 * ∑ m : Grid3 N,
          let vt : Fin 5 → ℝ := fun c => gridIterFwdDiff h γ (u t c) m
          dotProduct vt ((A0 t m).mulVec vt)) T' s ∧
      |T'| ≤
        (625 * B_pos + 75 * C_coeff + (25 / 4 : ℝ)) *
          (∑ c : Fin 5, gridL2Sq h (gridIterFwdDiff h γ (u s c))) +
        (125 / 4 : ℝ) * L_rhs ^ 2 * (1 + W) ^ 2 := by
  intro L_rhs
  let v : Grid3 N → Fin 5 → ℝ := fun m c => gridIterFwdDiff h γ (u s c) m
  let R_rem : Fin 5 → Grid3 N → ℝ := fun c m =>
    - (∑ i : Fin 3, ∑ d : Fin 5,
        (gridIterFwdDiff h γ
          (fun n => B_mat i n c d * gridCenDiff h i (u s d) n) m -
         B_mat i m c d * gridCenDiff h i (fun n => v n d) m)) +
    gridIterFwdDiff h γ (F_til c) m
  let S₁ : ℝ := h ^ 3 * ∑ m : Grid3 N, ∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b
  let S₂ : ℝ := h ^ 3 * ∑ m : Grid3 N, ∑ i : Fin 3,
    dotProduct (v m) ((Ak i m).mulVec (fun d => gridCenDiff h i (fun n => v n d) m))
  let S₃ : ℝ := h ^ 3 * ∑ m : Grid3 N,
    dotProduct (v m) ((A0 s m).mulVec (fun c => R_rem c m))
  have hd_quad : HasDerivAt (fun t =>
      h ^ 3 * ∑ m : Grid3 N,
        let vt : Fin 5 → ℝ := fun c => gridIterFwdDiff h γ (u t c) m
        dotProduct vt ((A0 t m).mulVec vt)) (S₁ - 2 * S₂ + 2 * S₃) s :=
    single_mode_quad_deriv_decomp γ u u' A0 A0' Ak B_mat F_til
      hdu hA0_sym hA0'_deriv hu'_eq hA0_B
  refine ⟨S₁ - 2 * S₂ + 2 * S₃, hd_quad, ?_⟩
  let V_sq : ℝ := ∑ c : Fin 5, gridL2Sq h (fun n => v n c)
  have hV_nn : 0 ≤ V_sq := Finset.sum_nonneg fun c _ => gridL2Sq_nonneg hh_pos.le _
  have hbd1 : |h ^ 3 * ∑ m : Grid3 N, ∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b| ≤
      625 * B_pos * V_sq := by
    have hswap : h ^ 3 * ∑ m : Grid3 N, ∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b =
        ∑ a : Fin 5, ∑ b : Fin 5, h ^ 3 * ∑ m : Grid3 N, A0' m a b * (v m a * v m b) := by
      calc h ^ 3 * ∑ m : Grid3 N, ∑ a : Fin 5, ∑ b : Fin 5, v m a * A0' m a b * v m b
          = ∑ m : Grid3 N, ∑ a : Fin 5, h ^ 3 * ∑ b : Fin 5, v m a * A0' m a b * v m b := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
        _ = ∑ a : Fin 5, ∑ m : Grid3 N, ∑ b : Fin 5, h ^ 3 * (v m a * A0' m a b * v m b) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
              Finset.mul_sum _ _ _
        _ = ∑ a : Fin 5, ∑ b : Fin 5, h ^ 3 * ∑ m : Grid3 N, A0' m a b * (v m a * v m b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
    rw [hswap]
    calc |∑ a : Fin 5, ∑ b : Fin 5, h ^ 3 * ∑ m : Grid3 N, A0' m a b * (v m a * v m b)|
        ≤ ∑ a : Fin 5, ∑ b : Fin 5, |h ^ 3 * ∑ m : Grid3 N, A0' m a b * (v m a * v m b)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, (25 * B_pos * V_sq) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have hpt : ∀ m : Grid3 N,
              |A0' m a b * (v m a * v m b)| ≤
                (25 * B_pos) * ((1 / 2 : ℝ) * ((v m a) ^ 2 + (v m b) ^ 2)) := by
            intro m; rw [abs_mul]
            have hamgm : |v m a * v m b| ≤ (1 / 2 : ℝ) * ((v m a) ^ 2 + (v m b) ^ 2) := by
              rw [abs_le]
              exact ⟨by nlinarith [sq_nonneg (v m a + v m b)],
                by nlinarith [sq_nonneg (v m a - v m b)]⟩
            exact mul_le_mul (hA0'_bd m a b) hamgm (abs_nonneg _) (by positivity)
          have hsv : h ^ 3 * ∑ m : Grid3 N, (1 / 2 : ℝ) * ((v m a) ^ 2 + (v m b) ^ 2) ≤ V_sq := by
            have he : h ^ 3 * ∑ m : Grid3 N, (1 / 2 : ℝ) * ((v m a) ^ 2 + (v m b) ^ 2) =
                (1 / 2 : ℝ) * (gridL2Sq h (fun n => v n a) + gridL2Sq h (fun n => v n b)) := by
              dsimp only [gridL2Sq]
              have h1 : ∑ m : Grid3 N, (1 / 2 : ℝ) * ((v m a) ^ 2 + (v m b) ^ 2) =
                  (1 / 2 : ℝ) * (∑ m : Grid3 N, (v m a) ^ 2 + ∑ m : Grid3 N, (v m b) ^ 2) := by
                rw [← Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [h1]; ring
            have ha := Finset.single_le_sum (f := fun c : Fin 5 => gridL2Sq h (fun n => v n c))
              (fun _ _ => gridL2Sq_nonneg hh_pos.le _) (Finset.mem_univ a)
            have hb := Finset.single_le_sum (f := fun c : Fin 5 => gridL2Sq h (fun n => v n c))
              (fun _ _ => gridL2Sq_nonneg hh_pos.le _) (Finset.mem_univ b)
            linarith
          calc |h ^ 3 * ∑ m : Grid3 N, A0' m a b * (v m a * v m b)|
              ≤ h ^ 3 * ∑ m : Grid3 N, |A0' m a b * (v m a * v m b)| := by
                rw [abs_mul, abs_of_nonneg (pow_nonneg hh_pos.le 3)]
                exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hh_pos.le 3)
            _ ≤ h ^ 3 * ∑ m : Grid3 N, (25 * B_pos) * ((1 / 2 : ℝ) * ((v m a) ^ 2 + (v m b) ^ 2)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hpt m) (pow_nonneg hh_pos.le 3)
            _ = (25 * B_pos) * (h ^ 3 * ∑ m : Grid3 N, (1 / 2 : ℝ) * ((v m a) ^ 2 + (v m b) ^ 2)) := by
                rw [← Finset.mul_sum]; ring
            _ ≤ 25 * B_pos * V_sq := by
                have hm := mul_le_mul_of_nonneg_left hsv (by positivity : 0 ≤ 25 * B_pos)
                linarith
      _ = 625 * B_pos * V_sq := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hbd2 :
      2 * |h ^ 3 * ∑ m : Grid3 N, ∑ i : Fin 3,
        dotProduct (v m) ((Ak i m).mulVec
          (fun d => gridCenDiff h i (fun n => v n d) m))| ≤
      75 * C_coeff * V_sq := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc 2 * |∑ i : Fin 3, h ^ 3 * ∑ m : Grid3 N,
            dotProduct (v m) ((Ak i m).mulVec
              (fun d => gridCenDiff h i (fun n => v n d) m))|
        ≤ 2 * ∑ i : Fin 3, |h ^ 3 * ∑ m : Grid3 N,
            dotProduct (v m) ((Ak i m).mulVec
              (fun d => gridCenDiff h i (fun n => v n d) m))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ i : Fin 3,
            ((1 / 2 : ℝ) *
              (∑ a : Fin 5, ∑ b : Fin 5,
                gridSupNorm (gridFwdDiff h i (fun n => Ak i n a b))) * V_sq) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            (gridCentered_sum_by_parts5 hh_pos i (hAk_sym i) v).2)
            (by norm_num)
      _ ≤ 2 * ∑ _i : Fin 3, ((1 / 2 : ℝ) * (25 * C_coeff) * V_sq) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hV_nn
          calc ∑ a : Fin 5, ∑ b : Fin 5,
                  gridSupNorm (gridFwdDiff h i (fun n => Ak i n a b))
              ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, C_coeff :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hAk_d1 i a b
            _ = 25 * C_coeff := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = 75 * C_coeff * V_sq := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hR_l2 : ∀ c : Fin 5, gridL2Norm h (R_rem c) ≤ L_rhs * (1 + W) :=
    fun c => single_mode_rem_l2_bound hh_pos hW_nn hBp_nn hCc_nn k hγ (u s) B_mat F_til
      hB_t hFt_t hu_h2 hu_sp c
  have hbd3 :
      2 * |h ^ 3 * ∑ m : Grid3 N,
        dotProduct (v m) ((A0 s m).mulVec (fun c => R_rem c m))| ≤
      (25 / 4 : ℝ) * V_sq + (125 / 4 : ℝ) * L_rhs ^ 2 * (1 + W) ^ 2 := by
    have hexp : h ^ 3 * ∑ m : Grid3 N,
        dotProduct (v m) ((A0 s m).mulVec (fun c => R_rem c m)) =
        ∑ a : Fin 5, ∑ c : Fin 5,
          h ^ 3 * ∑ m : Grid3 N, (v m a * A0 s m a c) * R_rem c m := by
      calc h ^ 3 * ∑ m : Grid3 N, dotProduct (v m) ((A0 s m).mulVec (fun c => R_rem c m))
          = ∑ m : Grid3 N, ∑ a : Fin 5, h ^ 3 * ((v m a) * ∑ c : Fin 5, A0 s m a c * R_rem c m) := by
            dsimp only [dotProduct, Matrix.mulVec]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
        _ = ∑ a : Fin 5, ∑ m : Grid3 N, ∑ c : Fin 5, h ^ 3 * ((v m a * A0 s m a c) * R_rem c m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ a : Fin 5, ∑ c : Fin 5, h ^ 3 * ∑ m : Grid3 N, (v m a * A0 s m a c) * R_rem c m := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    rw [hexp]
    have hpair_ac : ∀ a c : Fin 5,
        2 * |h ^ 3 * ∑ m : Grid3 N, (v m a * A0 s m a c) * R_rem c m| ≤
        (5 / 4 : ℝ) * (gridL2Sq h (fun n => v n a) + L_rhs ^ 2 * (1 + W) ^ 2) := by
      intro a c
      have hcs := gridInner_abs_le_l2 hh_pos.le
        (fun m => v m a * A0 s m a c) (R_rem c)
      have hva_l2 : gridL2Norm h (fun m => v m a * A0 s m a c) ≤
          (5 / 4 : ℝ) * gridL2Norm h (fun n => v n a) := by
        have hp := gridL2Norm_pointwise_mul_le hh_pos.le
          (fun m => A0 s m a c) (fun n => v n a)
        have hfn : (fun m => A0 s m a c * v m a) =
            fun m => v m a * A0 s m a c := funext fun _ => mul_comm _ _
        rw [hfn] at hp
        exact le_trans hp (mul_le_mul_of_nonneg_right
          (gridSupNorm_le_iff.mpr fun m => hA0_bd m a c)
          (gridL2Norm_nonneg h _))
      have hprod := mul_le_mul hva_l2 (hR_l2 c) (gridL2Norm_nonneg h _)
        (mul_nonneg (by norm_num) (gridL2Norm_nonneg h _))
      have hsq_v : (gridL2Norm h (fun n => v n a)) ^ 2 = gridL2Sq h (fun n => v n a) :=
        Real.sq_sqrt (gridL2Sq_nonneg hh_pos.le _)
      have hamgm : 2 * (gridL2Norm h (fun n => v n a) * (L_rhs * (1 + W))) ≤
          gridL2Sq h (fun n => v n a) + L_rhs ^ 2 * (1 + W) ^ 2 := by
        nlinarith [sq_nonneg (gridL2Norm h (fun n => v n a) - L_rhs * (1 + W)), hsq_v]
      nlinarith [hcs, hprod, hamgm]
    calc 2 * |∑ a : Fin 5, ∑ c : Fin 5,
            h ^ 3 * ∑ m : Grid3 N, (v m a * A0 s m a c) * R_rem c m|
        ≤ 2 * ∑ a : Fin 5, |∑ c : Fin 5,
            h ^ 3 * ∑ m : Grid3 N, (v m a * A0 s m a c) * R_rem c m| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ a : Fin 5, ∑ c : Fin 5,
            |h ^ 3 * ∑ m : Grid3 N, (v m a * A0 s m a c) * R_rem c m| :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ = ∑ a : Fin 5, ∑ c : Fin 5,
            2 * |h ^ 3 * ∑ m : Grid3 N, (v m a * A0 s m a c) * R_rem c m| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      _ ≤ ∑ a : Fin 5, ∑ _c : Fin 5,
            ((5 / 4 : ℝ) * (gridL2Sq h (fun n => v n a) + L_rhs ^ 2 * (1 + W) ^ 2)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hpair_ac a c
      _ = (25 / 4 : ℝ) * V_sq + (125 / 4 : ℝ) * L_rhs ^ 2 * (1 + W) ^ 2 := by
          dsimp only [V_sq]
          simp only [Fin.sum_univ_five]
          ring
  have hS1 : |S₁| ≤ 625 * B_pos * V_sq := hbd1
  have hS2 : 2 * |S₂| ≤ 75 * C_coeff * V_sq := hbd2
  have hS3 : 2 * |S₃| ≤ (25 / 4 : ℝ) * V_sq + (125 / 4 : ℝ) * L_rhs ^ 2 * (1 + W) ^ 2 := hbd3
  have htri1 : |S₁ - 2 * S₂ + 2 * S₃| ≤ |S₁ - 2 * S₂| + 2 * |S₃| := by
    have h1 := abs_add_le (S₁ - 2 * S₂) (2 * S₃)
    rwa [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h1
  have htri2 : |S₁ - 2 * S₂| ≤ |S₁| + 2 * |S₂| := by
    have h1 : |S₁ + (-(2 * S₂))| ≤ |S₁| + |-(2 * S₂)| := abs_add_le _ _
    rw [← sub_eq_add_neg, abs_neg, abs_mul 2 S₂, show |(2 : ℝ)| = 2 by norm_num] at h1
    exact h1
  dsimp only [V_sq, v] at hS1 hS2 hS3
  linarith [htri1, htri2, hS1, hS2, hS3]

/-- **Universal Tame Discrete Energy Derivative Bound (`exists_gridWaveEnergy_deriv_tame_bound`)**:
For every `k : ℕ` and every `W^{max(1, ⌊(k+1)/2⌋), ∞}_h` ceiling `B_w_sup`, there exists a
mesh-independent constant `C_E ≥ 0` such that along any symmetric discrete ODE trajectory `w`
on `[-T, T]`, `|(d/ds) E_k(w s)| ≤ C_E * (1 + E_k(w s))`! -/
private lemma exists_gridWaveEnergy_deriv_tame_bound {P_box : ℝ} (hP_box : 0 < P_box)
    {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    (hP_per : ∀ (z : SpacetimePt4) (i : Fin 3) (lam : Fin 4),
      P (z + (2 * P_box) • basisE4 (spatialIdx4 i)) lam = P z lam)
    (T : ℝ) (k : ℕ) (B_w_sup : ℝ) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧
      ∀ (N : ℕ) [NeZero N], ∀ s ∈ Icc (-T) T, ∀ w : ℝ → GridWaveState N,
        (∀ t m c, (w t m c).IsSymm) →
        (∀ m, matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 5) →
        gridWaveStateSupSum (2 * P_box / (N : ℝ)) (max 1 ((k + 1) / 2)) (w s) ≤ B_w_sup →
        (∀ m c α β,
          HasDerivAt (fun t => w t m c α β) (gridWaveRHS P_box N P s (w s) m c α β) s) →
        let h : ℝ := 2 * P_box / (N : ℝ)
        ∃ E' : ℝ,
          HasDerivAt (fun t => gridWaveEnergy h k (w t)) E' s ∧
          |E'| ≤ C_E * (1 + gridWaveEnergy h k (w s)) := by
  obtain ⟨C_coeff, hCc_nn, hcoeff⟩ := exists_tame_redWave_coeffs hP_box hP_cd hP_per T k B_w_sup
  let B_pos : ℝ := max 0 B_w_sup
  have hBp_nn : 0 ≤ B_pos := le_max_left 0 B_w_sup
  let K_card : ℝ := ((multiIndicesUpTo3 k).card : ℝ)
  let C_comm_k : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k
  let L_rhs : ℝ := 15 * C_comm_k * C_coeff * (1 + B_pos) + C_coeff
  let C_E : ℝ :=
    2 * (625 * B_pos + 75 * C_coeff + (25 / 4 : ℝ)) +
    16 * K_card * (125 / 4 : ℝ) * L_rhs ^ 2 * (2 + 25600 * K_card)
  refine ⟨C_E, by dsimp only [C_E, K_card, L_rhs, C_comm_k]; positivity, ?_⟩
  intro N _ s hs w hw_sym hw_near hw_sup hdw h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  let W : ℝ := gridWaveStateSobolevSum h k (w s)
  have hW_nn : 0 ≤ W := gridWaveStateSobolevSum_nonneg h k (w s)
  have hnear_sym : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w s m 0) - etaMat4) ≤ 1 / 5 := by
    intro m; rw [symPart4_eq_self (hw_sym s m 0)]; exact hw_near m
  obtain ⟨hlo_E, _, hE_nn⟩ := gridWaveEnergy_equiv_sobolevSq hh_pos.le k hnear_sym
  obtain ⟨_, _, hW_sq_le⟩ := gridWaveStateSobolevSum_bounds_of_energy hh_pos.le k hnear_sym
  obtain ⟨hAk_d1, hB_t, hFt_t⟩ := hcoeff N s hs (w s) (hw_sym s) hw_near hw_sup
  have htri3 : ∀ (c : Fin 5) (α β : Fin 4) (F : Fin 5 → Fin 4 → Fin 4 → ℝ),
      (∀ p q r, 0 ≤ F p q r) → F c α β ≤ ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 4, F p q r :=
    fun c α β F hF =>
      le_trans (Finset.single_le_sum (f := fun r => F c α r) (fun r _ => hF c α r) (Finset.mem_univ β))
        (le_trans (Finset.single_le_sum (f := fun q => ∑ r, F c q r)
          (fun q _ => Finset.sum_nonneg fun r _ => hF c q r) (Finset.mem_univ α))
          (Finset.single_le_sum (f := fun p => ∑ q, ∑ r, F p q r)
            (fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ => hF p q r)
            (Finset.mem_univ c)))
  have hp_bd : ∀ (m : Grid3 N) (α β : Fin 4), |w s m 1 α β| ≤ B_pos := by
    intro m α β
    have h1 : |w s m 1 α β| ≤ gridSupNorm (fun n => w s n 1 α β) :=
      abs_le_gridSupNorm (fun n => w s n 1 α β) m
    have h2 : gridSupNorm (fun n => w s n 1 α β) ≤
        gridDiffSupNorm h (max 1 ((k + 1) / 2)) (fun n => w s n 1 α β) :=
      Finset.single_le_sum
        (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun n => w s n 1 α β)))
        (fun _ _ => gridSupNorm_nonneg _)
        (mem_multiIndicesUpTo3_iff.mpr (show ([] : List (Fin 3)).length ≤ _ from Nat.zero_le _))
    have h3 := htri3 1 α β
      (fun p q r => gridDiffSupNorm h (max 1 ((k + 1) / 2)) (fun n => w s n p q r))
      (fun _ _ _ => gridDiffSupNorm_nonneg _ _ _)
    exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans hw_sup (le_max_right 0 B_w_sup))))
  have hA0_deriv_all : ∀ m : Grid3 N, ∃ A0' : Matrix (Fin 5) (Fin 5) ℝ,
      (∀ a b : Fin 5, HasDerivAt (fun t => redWaveA0 (w t m 0) a b) (A0' a b) s) ∧
      (∀ a b : Fin 5, |A0' a b| ≤ 25 * B_pos) := by
    intro m
    have hd0 : ∀ α β : Fin 4, HasDerivAt (fun t => w t m 0 α β) (w s m 1 α β) s := by
      intro α β
      have hd := hdw m 0 α β
      rw [gridWaveRHS_slot_zero P s (hnear_sym m), symPart4_eq_self (hw_sym s m 1)] at hd
      exact hd
    exact hasDerivAt_redWaveA0_of_near (fun t => hw_sym t m 0) (hw_near m) hd0 hBp_nn (hp_bd m)
  choose A0' hA0'_deriv hA0'_bd using hA0_deriv_all
  have hA0_entry_bd : ∀ (m : Grid3 N) (a c : Fin 5), |redWaveA0 (w s m 0) a c| ≤ 5 / 4 := by
    intro m a c
    have hl1 := (near_etaMat4_invertible_and_inv_bound (hnear_sym m)).2.2
    have hGi : ∀ p q : Fin 4, |(symPart4 (w s m 0))⁻¹ p q| ≤ 5 / 4 := by
      intro p q
      have ha := abs_entry_le_matL1Norm4 ((symPart4 (w s m 0))⁻¹ - etaMat4) p q
      rw [Matrix.sub_apply] at ha
      have heta : |etaMat4 p q| ≤ 1 := by
        dsimp only [etaMat4, minkowskiMetric4]; fin_cases p <;> fin_cases q <;> norm_num
      have htri : |(symPart4 (w s m 0))⁻¹ p q| ≤
          |etaMat4 p q| + |(symPart4 (w s m 0))⁻¹ p q - etaMat4 p q| := by
        have heq : (symPart4 (w s m 0))⁻¹ p q =
            etaMat4 p q + ((symPart4 (w s m 0))⁻¹ p q - etaMat4 p q) := by ring
        (conv_lhs => rw [heq]); exact abs_add_le _ _
      linarith [hnear_sym m]
    dsimp only [redWaveA0, Matrix.of_apply]
    split_ifs
    · norm_num
    · rw [abs_neg]; exact hGi 0 0
    · exact hGi _ _
    · norm_num
    · norm_num
  have hterm_deriv : ∀ γ ∈ multiIndicesUpTo3 k, ∀ (μ ν : Fin 4),
      ∃ T' : ℝ,
        HasDerivAt (fun t =>
          h ^ 3 * ∑ m : Grid3 N,
            let vt : Fin 5 → ℝ := fun c => gridIterFwdDiff h γ (fun n => w t n c μ ν) m
            dotProduct vt ((redWaveA0 (w t m 0)).mulVec vt)) T' s ∧
        |T'| ≤
          (625 * B_pos + 75 * C_coeff + (25 / 4 : ℝ)) *
            (∑ c : Fin 5, gridL2Sq h (gridIterFwdDiff h γ (fun n => w s n c μ ν))) +
          (125 / 4 : ℝ) * L_rhs ^ 2 * (1 + W) ^ 2 := by
    intro γ hγ μ ν
    exact gridWaveEnergy_single_mode_deriv_bound hh_pos hW_nn hBp_nn hCc_nn k hγ
      (fun t c n => w t n c μ ν)
      (fun c n => gridWaveRHS P_box N P s (w s) n c μ ν)
      (fun t m => redWaveA0 (w t m 0)) A0'
      (fun i m => redWaveAk (w s m 0) i)
      (fun i m => (redWaveA0 (w s m 0))⁻¹ * redWaveAk (w s m 0) i)
      (fun c m => ((redWaveA0 (w s m 0))⁻¹.mulVec
        (fun d => redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w s m) d μ ν)) c)
      (fun c m => hdw m c μ ν)
      (fun m => redWaveA0_isSymm (w s m 0))
      hA0_entry_bd hA0'_deriv hA0'_bd
      (fun i m => redWaveAk_isSymm (w s m 0) i)
      hAk_d1 hB_t (fun c => hFt_t c μ ν)
      (fun d => htri3 d μ ν (fun p q r => gridSobolevNorm h k (fun n => w s n p q r))
        (fun _ _ _ => gridSobolevNorm_nonneg _ _ _))
      (fun d => le_trans
        (gridDiffSupNorm_mono h (le_max_right 1 ((k + 1) / 2)) (fun n => w s n d μ ν))
        (le_trans
          (htri3 d μ ν (fun p q r => gridDiffSupNorm h (max 1 ((k + 1) / 2)) (fun n => w s n p q r))
            (fun _ _ _ => gridDiffSupNorm_nonneg _ _ _))
          (le_trans hw_sup (le_max_right 0 B_w_sup))))
      (fun c n => by dsimp only [gridWaveRHS, Matrix.of_apply, Matrix.mulVec, dotProduct])
      (fun i m vec => by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (redWaveA0_posDef_and_quad_bounds (hnear_sym m)).2.2,
          Matrix.one_mul])
  classical
  choose T_fn hT_hd hT_bd using fun (γ : {x // x ∈ multiIndicesUpTo3 k}) (μ ν : Fin 4) =>
    hterm_deriv γ.1 γ.2 μ ν
  let E' : ℝ := ∑ γ : {x // x ∈ multiIndicesUpTo3 k}, ∑ μ : Fin 4, ∑ ν : Fin 4, T_fn γ μ ν
  have hdE : HasDerivAt (fun t => gridWaveEnergy h k (w t)) E' s := by
    have hfn : (fun t => gridWaveEnergy h k (w t)) =
        fun t => ∑ γ : {x // x ∈ multiIndicesUpTo3 k}, ∑ μ : Fin 4, ∑ ν : Fin 4,
          h ^ 3 * ∑ m : Grid3 N,
            let vt : Fin 5 → ℝ := fun c => gridIterFwdDiff h γ.1 (fun n => w t n c μ ν) m
            dotProduct vt ((redWaveA0 (w t m 0)).mulVec vt) := by
      funext t; dsimp only [gridWaveEnergy]
      exact (Finset.sum_attach (multiIndicesUpTo3 k) _).symm
    rw [hfn]
    exact HasDerivAt.fun_sum fun γ _ => HasDerivAt.fun_sum fun μ _ =>
      HasDerivAt.fun_sum fun ν _ => hT_hd γ μ ν
  refine ⟨E', hdE, ?_⟩
  have hsum_bd : |E'| ≤
      (625 * B_pos + 75 * C_coeff + (25 / 4 : ℝ)) * gridWaveSobolevSq h k (w s) +
      16 * K_card * (125 / 4 : ℝ) * L_rhs ^ 2 * (1 + W) ^ 2 := by
    calc |E'|
        ≤ ∑ γ : {x // x ∈ multiIndicesUpTo3 k}, ∑ μ : Fin 4, ∑ ν : Fin 4, |T_fn γ μ ν| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun γ _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun μ _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ γ : {x // x ∈ multiIndicesUpTo3 k}, ∑ μ : Fin 4, ∑ ν : Fin 4,
            ((625 * B_pos + 75 * C_coeff + (25 / 4 : ℝ)) *
              (∑ c : Fin 5, gridL2Sq h (gridIterFwdDiff h γ.1 (fun n => w s n c μ ν))) +
             (125 / 4 : ℝ) * L_rhs ^ 2 * (1 + W) ^ 2) :=
          Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun μ _ =>
            Finset.sum_le_sum fun ν _ => hT_bd γ μ ν
      _ = (625 * B_pos + 75 * C_coeff + (25 / 4 : ℝ)) * gridWaveSobolevSq h k (w s) +
          16 * K_card * (125 / 4 : ℝ) * L_rhs ^ 2 * (1 + W) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · congr 1
            exact Finset.sum_attach (multiIndicesUpTo3 k)
              (fun x => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ c : Fin 5,
                gridL2Sq h (gridIterFwdDiff h x (fun n => w s n c μ ν)))
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              Fintype.card_coe, nsmul_eq_mul, K_card]
            ring
  have h1W_sq : (1 + W) ^ 2 ≤ (2 + 25600 * K_card) * (1 + gridWaveEnergy h k (w s)) := by
    have h2 : (1 + W) ^ 2 ≤ 2 * (1 + W ^ 2) := by nlinarith [sq_nonneg (W - 1)]
    have hK_nn : 0 ≤ K_card := Nat.cast_nonneg _
    nlinarith [h2, hW_sq_le, hE_nn, hK_nn]
  have hsob_le : gridWaveSobolevSq h k (w s) ≤ 2 * (1 + gridWaveEnergy h k (w s)) := by
    linarith [hlo_E, hE_nn]
  have hm1 := mul_le_mul_of_nonneg_left hsob_le
    (by positivity : 0 ≤ 625 * B_pos + 75 * C_coeff + (25 / 4 : ℝ))
  have hm2 := mul_le_mul_of_nonneg_left h1W_sq
    (by dsimp only [K_card]; positivity : 0 ≤ 16 * K_card * (125 / 4 : ℝ) * L_rhs ^ 2)
  dsimp only [C_E]
  linarith [hsum_bd, hm1, hm2]

/-- Connectedness / clopen induction on a closed interval `[a, b]`. -/
private lemma clopen_rel_subset_Icc {a b : ℝ} {S : Set ℝ}
    {s₀ : ℝ} (hs₀_I : s₀ ∈ Icc a b) (hs₀_S : s₀ ∈ S)
    (hS_closed : IsClosed S)
    (hS_rel_open : ∀ x ∈ Icc a b ∩ S, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ (Icc a b ∩ U) ⊆ S) :
    Icc a b ⊆ S := by
  let U : Set ℝ := {y : ℝ | ∃ V : Set ℝ, IsOpen V ∧ y ∈ V ∧ (Icc a b ∩ V) ⊆ S}
  have hU_open : IsOpen U :=
    isOpen_iff_forall_mem_open.mpr fun y ⟨V, hVo, hyV, hVS⟩ =>
      ⟨V, fun z hzV => ⟨V, hVo, hzV, hVS⟩, hVo, hyV⟩
  have hIU_sub : Icc a b ∩ U ⊆ S := fun y ⟨hyI, V, _, hyV, hVS⟩ => hVS ⟨hyI, hyV⟩
  have hcov : Icc a b ⊆ U ∪ Sᶜ := by
    intro y hyI
    by_cases hyS : y ∈ S
    · exact Or.inl (hS_rel_open y ⟨hyI, hyS⟩)
    · exact Or.inr hyS
  intro y hyI
  by_contra hyS
  have hne_U : (Icc a b ∩ U).Nonempty := ⟨s₀, hs₀_I, hS_rel_open s₀ ⟨hs₀_I, hs₀_S⟩⟩
  have hne_Sc : (Icc a b ∩ Sᶜ).Nonempty := ⟨y, hyI, hyS⟩
  obtain ⟨z, hzI, hzU, hzSc⟩ :=
    isPreconnected_Icc U Sᶜ hU_open hS_closed.isOpen_compl hcov hne_U hne_Sc
  exact hzSc (hIU_sub ⟨hzI, hzU⟩)

/-- Two-sided linear Grönwall inequality on `[s₀ - δ, s₀ + δ]` (`0 ≤ δ`, `0 ≤ C`):
if `|f'(s)| ≤ C * (1 + f s)` across `[s₀ - δ, s₀ + δ]`, then
`f s ≤ Real.exp (C * δ) * (1 + f s₀)` for all `s ∈ [s₀ - δ, s₀ + δ]`. -/
private lemma two_sided_linear_gronwall_Icc {s₀ δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ t ∈ Icc (s₀ - δ) (s₀ + δ), HasDerivAt f (f' t) t)
    (hf'_bd : ∀ t ∈ Icc (s₀ - δ) (s₀ + δ), |f' t| ≤ C * (1 + f t))
    {s : ℝ} (hs : s ∈ Icc (s₀ - δ) (s₀ + δ)) :
    f s ≤ Real.exp (C * δ) * (1 + f s₀) := by
  have hs₀_mem : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hf_cont : ContinuousOn f (Icc (s₀ - δ) (s₀ + δ)) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  by_cases hge : s₀ ≤ s
  · let G : ℝ → ℝ := fun t => Real.exp (- C * (t - s₀)) * (1 + f t)
    have hG_cont : ContinuousOn G (Icc s₀ (s₀ + δ)) := by
      refine (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul ?_
      exact continuousOn_const.add (hf_cont.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
    have hG_d : ∀ t ∈ Ioo s₀ (s₀ + δ),
        HasDerivAt G (Real.exp (- C * (t - s₀)) * (f' t - C * (1 + f t))) t ∧
        Real.exp (- C * (t - s₀)) * (f' t - C * (1 + f t)) ≤ 0 := by
      intro t ht
      have ht_I : t ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith [ht.1], ht.2.le⟩
      have hexp_d : HasDerivAt (fun τ => Real.exp (- C * (τ - s₀)))
          (Real.exp (- C * (t - s₀)) * (- C)) t := by
        have hlin : HasDerivAt (fun τ => - C * (τ - s₀)) (- C * 1) t :=
          ((hasDerivAt_id' t).sub_const s₀).const_mul (- C)
        rw [mul_one] at hlin
        exact hlin.exp
      have hd := hexp_d.mul ((hf_deriv t ht_I).const_add 1)
      have hrw : Real.exp (- C * (t - s₀)) * (- C) * (1 + f t) +
          Real.exp (- C * (t - s₀)) * f' t =
          Real.exp (- C * (t - s₀)) * (f' t - C * (1 + f t)) := by ring
      rw [hrw] at hd
      refine ⟨hd, mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_⟩
      linarith [(abs_le.mp (hf'_bd t ht_I)).2]
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ (s₀ + δ)) hG_cont
      (by rw [interior_Icc]; exact fun t ht => (hG_d t ht).1.hasDerivWithinAt)
      (by rw [interior_Icc]; exact fun t ht => (hG_d t ht).2)
    have hle_G : G s ≤ G s₀ := hanti ⟨le_rfl, by linarith⟩ ⟨hge, hs.2⟩ hge
    dsimp only [G] at hle_G
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hle_G
    have hm := mul_le_mul_of_nonneg_left hle_G (Real.exp_pos (C * (s - s₀))).le
    have hexp_c : Real.exp (C * (s - s₀)) * (Real.exp (- C * (s - s₀)) * (1 + f s)) = 1 + f s := by
      rw [← mul_assoc, ← Real.exp_add]
      have hz : C * (s - s₀) + - C * (s - s₀) = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    rw [hexp_c] at hm
    have hexp_le : Real.exp (C * (s - s₀)) ≤ Real.exp (C * δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hC)
    by_cases hC0 : C = 0
    · subst hC0
      simp only [zero_mul, Real.exp_zero, one_mul] at hm ⊢
      linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have h1f0_nn : 0 ≤ 1 + f s₀ := by
        nlinarith [abs_nonneg (f' s₀), hf'_bd s₀ hs₀_mem, hCpos]
      have hm2 := mul_le_mul_of_nonneg_right hexp_le h1f0_nn
      linarith [hm, hm2]
  · have hle_s : s ≤ s₀ := le_of_not_ge hge
    let G : ℝ → ℝ := fun t => Real.exp (C * (t - s₀)) * (1 + f t)
    have hG_cont : ContinuousOn G (Icc (s₀ - δ) s₀) := by
      refine (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul ?_
      exact continuousOn_const.add (hf_cont.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
    have hG_d : ∀ t ∈ Ioo (s₀ - δ) s₀,
        HasDerivAt G (Real.exp (C * (t - s₀)) * (f' t + C * (1 + f t))) t ∧
        0 ≤ Real.exp (C * (t - s₀)) * (f' t + C * (1 + f t)) := by
      intro t ht
      have ht_I : t ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨ht.1.le, by linarith [ht.2]⟩
      have hexp_d : HasDerivAt (fun τ => Real.exp (C * (τ - s₀)))
          (Real.exp (C * (t - s₀)) * C) t := by
        have hlin : HasDerivAt (fun τ => C * (τ - s₀)) (C * 1) t :=
          ((hasDerivAt_id' t).sub_const s₀).const_mul C
        rw [mul_one] at hlin
        exact hlin.exp
      have hd := hexp_d.mul ((hf_deriv t ht_I).const_add 1)
      have hrw : Real.exp (C * (t - s₀)) * C * (1 + f t) +
          Real.exp (C * (t - s₀)) * f' t =
          Real.exp (C * (t - s₀)) * (f' t + C * (1 + f t)) := by ring
      rw [hrw] at hd
      refine ⟨hd, mul_nonneg (Real.exp_pos _).le ?_⟩
      linarith [(abs_le.mp (hf'_bd t ht_I)).1]
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s₀ - δ) s₀) hG_cont
      (by rw [interior_Icc]; exact fun t ht => (hG_d t ht).1.hasDerivWithinAt)
      (by rw [interior_Icc]; exact fun t ht => (hG_d t ht).2)
    have hle_G : G s ≤ G s₀ := hmono ⟨hs.1, hle_s⟩ ⟨by linarith, le_rfl⟩ hle_s
    dsimp only [G] at hle_G
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hle_G
    have hm := mul_le_mul_of_nonneg_left hle_G (Real.exp_pos (- C * (s - s₀))).le
    have hexp_c : Real.exp (- C * (s - s₀)) * (Real.exp (C * (s - s₀)) * (1 + f s)) = 1 + f s := by
      rw [← mul_assoc, ← Real.exp_add]
      have hz : - C * (s - s₀) + C * (s - s₀) = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    rw [hexp_c] at hm
    have hexp_le : Real.exp (- C * (s - s₀)) ≤ Real.exp (C * δ) :=
      Real.exp_le_exp.mpr (by
        have h1 : -(s - s₀) ≤ δ := by linarith [hs.1]
        have hm' := mul_le_mul_of_nonneg_left h1 hC
        linarith)
    by_cases hC0 : C = 0
    · subst hC0
      simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at hm ⊢
      linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have h1f0_nn : 0 ≤ 1 + f s₀ := by
        nlinarith [abs_nonneg (f' s₀), hf'_bd s₀ hs₀_mem, hCpos]
      have hm2 := mul_le_mul_of_nonneg_right hexp_le h1f0_nn
      linarith [hm, hm2]

/-- Uniform mesh-independent initial energy bound `E_k(gridWaveInit P_box N g_bar s₀) ≤ E_init_max k`
across all `N ≥ 1` and all `s₀ ∈ [-T, T]`. -/
private lemma exists_uniform_init_wave_energy_bound {P_box : ℝ} (hP_box : 0 < P_box)
    {g_bar : Sym2Field4}
    (hg_cd : ∀ α β : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => g_bar z α β))
    (hg_sym : ∀ z : SpacetimePt4, (g_bar z).IsSymm)
    (hg_per : ∀ (z : SpacetimePt4) (i : Fin 3),
      g_bar (z + (2 * P_box) • basisE4 (spatialIdx4 i)) = g_bar z)
    (hg_near : ∀ z : SpacetimePt4, matL1Norm4 (g_bar z - etaMat4) ≤ 1 / 100)
    (T : ℝ) (k : ℕ) :
    ∃ E_init : ℝ, 0 ≤ E_init ∧
      ∀ (N : ℕ) [NeZero N], ∀ s₀ ∈ Icc (-T) T,
        gridWaveEnergy (2 * P_box / (N : ℝ)) k (gridWaveInit P_box N g_bar s₀) ≤ E_init := by
  have hslot_fn : ∀ (c : Fin 5) (α β : Fin 4), ∃ F_c : SpacetimePt4 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F_c ∧
      (∀ (z : SpacetimePt4) (i : Fin 3),
        F_c (z + (2 * P_box) • basisE4 (spatialIdx4 i)) = F_c z) ∧
      ∀ (N : ℕ) (s₀ : ℝ) (m : Grid3 N),
        gridWaveInit P_box N g_bar s₀ m c α β =
          F_c (mkSpacetimePt4 s₀ (gridPoint3 P_box N m)) := by
    intro c α β
    by_cases hc0 : c = 0
    · subst hc0
      refine ⟨fun z => g_bar z α β, hg_cd α β,
        fun z i => congrFun (congrFun (hg_per z i) α) β,
        fun N s₀ m => by dsimp only [gridWaveInit, Matrix.of_apply]; simp⟩
    · by_cases hc1 : c = 1
      · subst hc1
        let F1 : SpacetimePt4 → ℝ := pderivE4 0 (fun q => g_bar q α β)
        have hcd1 : ContDiff ℝ (⊤ : ℕ∞) F1 :=
          (ContinuousLinearMap.apply ℝ ℝ (basisE4 0)).contDiff.comp
            ((hg_cd α β).fderiv_right (by simp))
        have hper1 : ∀ (z : SpacetimePt4) (i : Fin 3),
            F1 (z + (2 * P_box) • basisE4 (spatialIdx4 i)) = F1 z :=
          fun z i => pderivE4_periodic_of_periodic
            (fun w => congrFun (congrFun (hg_per w i) α) β) 0 z
        exact ⟨F1, hcd1, hper1, fun N s₀ m => by dsimp only [gridWaveInit, Matrix.of_apply, F1]; simp⟩
      · have hc2 : 2 ≤ c.val := by omega
        let idx : Fin 3 := ⟨c.val - 2, by omega⟩
        let Fc : SpacetimePt4 → ℝ := pderivE4 (spatialIdx4 idx) (fun q => g_bar q α β)
        have hcdc : ContDiff ℝ (⊤ : ℕ∞) Fc :=
          (ContinuousLinearMap.apply ℝ ℝ (basisE4 (spatialIdx4 idx))).contDiff.comp
            ((hg_cd α β).fderiv_right (by simp))
        have hperc : ∀ (z : SpacetimePt4) (i : Fin 3),
            Fc (z + (2 * P_box) • basisE4 (spatialIdx4 i)) = Fc z :=
          fun z i => pderivE4_periodic_of_periodic
            (fun w => congrFun (congrFun (hg_per w i) α) β) (spatialIdx4 idx) z
        refine ⟨Fc, hcdc, hperc, fun N s₀ m => ?_⟩
        dsimp only [gridWaveInit, Matrix.of_apply, Fc, idx]
        simp [hc0, hc1, hc2]
  choose F_c hFc_cd hFc_per hFc_eq using fun (p : Fin 5 × Fin 4 × Fin 4) =>
    hslot_fn p.1 p.2.1 p.2.2
  have hbds : ∀ p : Fin 5 × Fin 4 × Fin 4, ∃ B_p : ℝ, 0 ≤ B_p ∧
      ∀ (N : ℕ) [NeZero N], ∀ s₀ ∈ Icc (-T) T,
        let h : ℝ := 2 * P_box / (N : ℝ)
        gridSobolevNorm h k
          (gridSample3 P_box N (fun x => F_c p (mkSpacetimePt4 s₀ x))) ≤
        (2 * P_box) ^ ((3 : ℝ) / 2) * B_p := by
    intro p
    obtain ⟨B_p, hBp_nn, hBp⟩ := exists_uniform_periodic_slab_sample_bound hP_box
      (hFc_cd p) (hFc_per p) T k
    exact ⟨B_p, hBp_nn, fun N _ s₀ hs₀ => (hBp N s₀ hs₀).2⟩
  choose B_p hBp_nn hBp_bd using hbds
  let W_max : ℝ := (2 * P_box) ^ ((3 : ℝ) / 2) *
    ∑ c : Fin 5, ∑ α : Fin 4, ∑ β : Fin 4, B_p (c, α, β)
  let E_init : ℝ := 120 * ((multiIndicesUpTo3 k).card : ℝ) * W_max ^ 2
  have hWm_nn : 0 ≤ W_max := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun α _ =>
      Finset.sum_nonneg fun β _ => hBp_nn (c, α, β))
  refine ⟨E_init, by dsimp only [E_init]; positivity, ?_⟩
  intro N _ s₀ hs₀
  let h : ℝ := 2 * P_box / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  let w₀ := gridWaveInit P_box N g_bar s₀
  have hnear0 : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w₀ m 0) - etaMat4) ≤ 1 / 5 := by
    intro m
    rw [symPart4_eq_self (gridWaveInit_isSymm hg_sym s₀ m 0)]
    have heq : gridWaveInit P_box N g_bar s₀ m 0 = g_bar (mkSpacetimePt4 s₀ (gridPoint3 P_box N m)) := by
      ext α β; dsimp only [gridWaveInit, Matrix.of_apply]; simp
    rw [heq]
    exact le_trans (hg_near _) (by norm_num)
  have hE_le := (gridWaveStateSobolevSum_bounds_of_energy hh_pos.le k hnear0).1
  have hW_le : gridWaveStateSobolevSum h k w₀ ≤ W_max := by
    dsimp only [gridWaveStateSobolevSum, W_max]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    have hfn : (fun n => w₀ n c α β) =
        gridSample3 P_box N (fun x => F_c (c, α, β) (mkSpacetimePt4 s₀ x)) :=
      funext fun m => hFc_eq (c, α, β) N s₀ m
    rw [hfn]
    exact hBp_bd (c, α, β) N s₀ hs₀
  have hW_sq : (gridWaveStateSobolevSum h k w₀) ^ 2 ≤ W_max ^ 2 := by
    nlinarith [gridWaveStateSobolevSum_nonneg h k w₀, hWm_nn, hW_le]
  exact le_trans hE_le (mul_le_mul_of_nonneg_left hW_sq (by positivity))

/-- **Uniform Mesh-Independent Lifespan & All-Order Sobolev Hierarchy on `[s₀ - δ_life, s₀ + δ_life]`
(`exists_uniform_grid_wave_family`)**:
Given `D : SeeleyPeriodicBackgroundData4`, there exist `δ_life > 0` (`δ_life ≤ D.r_u / 4`) and a
sequence `M_energy : ℕ → ℝ` (`0 ≤ M_energy k`), **both completely independent of mesh cardinality
`N` and initial slice `s₀ ∈ [-D.r_u / 2, 0]`**, such that for every `s₀ ∈ [-D.r_u / 2, 0]` and every
`N ≥ 1` (`[NeZero N]`), the discrete periodic reduced Einstein ODE admits a global smooth curve
`w : ℝ → GridWaveState N` solving the exact unmodified discrete PDE across `[s₀ - δ_life, s₀ + δ_life]`
with `matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 10` and `gridWaveEnergy h k (w s) ≤ M_energy k` for
**every** order `k : ℕ`! -/
theorem exists_uniform_grid_wave_family {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) :
    ∃ (δ_life : ℝ) (M_energy : ℕ → ℝ),
      0 < δ_life ∧ δ_life ≤ D.r_u / 4 ∧
      (∀ k : ℕ, 0 ≤ M_energy k) ∧
      ∀ s₀ ∈ Icc (-D.r_u / 2) 0, ∀ (N : ℕ) [NeZero N],
        ∃ w : ℝ → GridWaveState N,
          w s₀ = gridWaveInit D.P_box N D.g_bar s₀ ∧
          (∀ (s : ℝ) (m : Grid3 N) (c : Fin 5), (w s m c).IsSymm) ∧
          (∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4),
            ContDiff ℝ (⊤ : ℕ∞) (fun s => w s m c α β)) ∧
          (∀ s ∈ Icc (s₀ - δ_life) (s₀ + δ_life),
            ∀ m : Grid3 N, matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 10) ∧
          (∀ s ∈ Icc (s₀ - δ_life) (s₀ + δ_life),
            ∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4),
              HasDerivAt (fun t => w t m c α β)
                (gridWaveRHS D.P_box N (prescribedGaugeVec4 D.g_bar) s (w s) m c α β) s) ∧
          (∀ (k : ℕ), ∀ s ∈ Icc (s₀ - δ_life) (s₀ + δ_life),
            gridWaveEnergy (2 * D.P_box / (N : ℝ)) k (w s) ≤ M_energy k) := by
  have hP_pos : 0 < D.P_box := by rw [D.hP_eq]; linarith [D.hrx_pos]
  let P : SpacetimePt4 → Fin 4 → ℝ := prescribedGaugeVec4 D.g_bar
  have hg_sym : ∀ z : SpacetimePt4, (D.g_bar z).IsSymm :=
    fun z => D.hg_bar_lorentz.symm z (Set.mem_univ z)
  obtain ⟨hP_cd, hP_per, _⟩ :=
    prescribedGaugeVec4_smooth_and_periodic D.hg_bar_cd D.hg_bar_lorentz D.hg_bar_per
  let T_slab : ℝ := D.r_u
  choose E_init_fn hE_init_nn hE_init_bd using fun (k : ℕ) =>
    exists_uniform_init_wave_energy_bound hP_pos D.hg_bar_cd hg_sym D.hg_bar_per
      D.hg_bar_near_mink T_slab k
  let B_8 : ℝ := 4 * (E_init_fn 8 + 1)
  have hB8_pos : 0 < B_8 := by dsimp only [B_8]; linarith [hE_init_nn 8]
  let C_sob4_8 : ℝ := stateSupFromEnergyConst D.P_box 4 8
  let B_sup8 : ℝ := C_sob4_8 * Real.sqrt (1 + B_8)
  have hBsup8_pos : 0 < B_sup8 :=
    mul_pos (stateSupFromEnergyConst_pos hP_pos 4 8) (Real.sqrt_pos.mpr (by linarith))
  obtain ⟨C_E8, hCE8_nn, hE8_deriv⟩ :=
    exists_gridWaveEnergy_deriv_tame_bound hP_pos hP_cd hP_per T_slab 8 B_sup8
  let Ψ_8 : ℝ := (C_E8 + 1) * (1 + B_8)
  have hΨ8_pos : 0 < Ψ_8 := by dsimp only [Ψ_8]; positivity
  let R_cut : ℝ := 1 + B_sup8
  have hRcut_pos : 0 < R_cut := by dsimp only [R_cut]; positivity
  let δ_life : ℝ := min (D.r_u / 4) (min (B_8 / (4 * Ψ_8)) (1 / (480 * B_sup8)))
  have hδ_pos : 0 < δ_life := by
    dsimp only [δ_life]
    exact lt_min (by linarith [D.hru_pos]) (lt_min (by positivity) (by positivity))
  have hδ_le_ru : δ_life ≤ D.r_u / 4 := min_le_left _ _
  have hδ_Ψ : δ_life * Ψ_8 ≤ B_8 / 4 := by
    have h1 : δ_life ≤ B_8 / (4 * Ψ_8) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_right h1 hΨ8_pos.le
    have hr : (B_8 / (4 * Ψ_8)) * Ψ_8 = B_8 / 4 := by field_simp [hΨ8_pos.ne']
    rwa [hr] at hm
  have hδ_metric : 16 * (δ_life * B_sup8) ≤ 1 / 30 := by
    have h1 : δ_life ≤ 1 / (480 * B_sup8) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 16 * B_sup8)
    have hr : (1 / (480 * B_sup8)) * (16 * B_sup8) = 1 / 30 := by field_simp [hBsup8_pos.ne']; ring
    linarith
  choose C_Ek_fn hCEk_nn hCEk_deriv using fun (m : ℕ) (B_s : ℝ) =>
    exists_gridWaveEnergy_deriv_tame_bound hP_pos hP_cd hP_per T_slab m B_s
  let M_higher : ℕ → ℝ := fun j =>
    Nat.recOn j B_8 fun j' M_prev =>
      let r_j : ℕ := max 1 (((8 + j' + 1) + 1) / 2)
      let B_sup_j : ℝ := stateSupFromEnergyConst D.P_box r_j (8 + j') * Real.sqrt (1 + max 0 M_prev)
      Real.exp (C_Ek_fn (8 + j' + 1) B_sup_j * δ_life) * (1 + E_init_fn (8 + j' + 1))
  let M_energy : ℕ → ℝ := fun k =>
    if k ≤ 8 then B_8 else M_higher (k - 8)
  have hM_higher_nn : ∀ j : ℕ, 0 ≤ M_higher j := by
    intro j; cases j with
    | zero => exact hB8_pos.le
    | succ j =>
        dsimp only [M_higher]
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hE_init_nn (8 + j + 1)])
  have hM_energy_nn : ∀ k : ℕ, 0 ≤ M_energy k := by
    intro k; dsimp only [M_energy]; split_ifs
    · exact hB8_pos.le
    · exact hM_higher_nn (k - 8)
  refine ⟨δ_life, M_energy, hδ_pos, hδ_le_ru, hM_energy_nn, ?_⟩
  intro s₀ hs₀ N _
  let h : ℝ := 2 * D.P_box / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  obtain ⟨w, hw_s0, hw_sym, hw_cd, hw_ode⟩ :=
    exists_grid_wave_ode_sol_on_ball (N := N) D.P_box hP_cd hg_sym s₀
      (show 0 < D.r_u / 2 by linarith [D.hru_pos]) hRcut_pos
  obtain ⟨k_b, hk_b_eq, hk_max4, hk_sob⟩ :
      ∃ k_b : ℕ, k_b = 8 ∧ max 1 ((k_b + 1) / 2) = 4 ∧ 4 + 3 ≤ k_b :=
    ⟨8, rfl, by decide, by decide⟩
  have hCsob_eq : stateSupFromEnergyConst D.P_box 4 k_b = C_sob4_8 := by
    subst hk_b_eq; rfl
  have hball_implies_sup : ∀ t : ℝ,
      (∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 10) →
      gridWaveEnergy h k_b (w t) ≤ B_8 →
      gridWaveStateSupSum h 4 (w t) ≤ B_sup8 ∧
      (∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4), |w t m c α β| ≤ R_cut) := by
    intro t hnear_t hE8_t
    have hnear5 : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w t m 0) - etaMat4) ≤ 1 / 5 := by
      intro m; rw [symPart4_eq_self (hw_sym t m 0)]; exact le_trans (hnear_t m) (by norm_num)
    have hsup4 : gridWaveStateSupSum h 4 (w t) ≤ B_sup8 := by
      have h1 := gridWaveStateSupSum_le_of_energy hP_pos (r := 4) (k := k_b) hk_sob hnear5
      dsimp only at h1
      rw [hCsob_eq] at h1
      refine le_trans h1 ?_
      dsimp only [B_sup8]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
        (stateSupFromEnergyConst_pos hP_pos 4 8).le
    refine ⟨hsup4, fun m c α β => ?_⟩
    have h1 : |w t m c α β| ≤ gridSupNorm (fun n => w t n c α β) := abs_le_gridSupNorm (fun n => w t n c α β) m
    have h2 : gridSupNorm (fun n => w t n c α β) ≤ gridDiffSupNorm h 4 (fun n => w t n c α β) :=
      Finset.single_le_sum
        (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun n => w t n c α β)))
        (fun _ _ => gridSupNorm_nonneg _)
        (mem_multiIndicesUpTo3_iff.mpr (show ([] : List (Fin 3)).length ≤ 4 from Nat.zero_le 4))
    have htri : ∀ (F : Fin 5 → Fin 4 → Fin 4 → ℝ), (∀ p q r, 0 ≤ F p q r) →
        F c α β ≤ ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 4, F p q r := fun F hF =>
      le_trans (Finset.single_le_sum (f := fun r => F c α r) (fun r _ => hF c α r) (Finset.mem_univ β))
        (le_trans (Finset.single_le_sum (f := fun q => ∑ r, F c q r)
          (fun q _ => Finset.sum_nonneg fun r _ => hF c q r) (Finset.mem_univ α))
          (Finset.single_le_sum (f := fun p => ∑ q, ∑ r, F p q r)
            (fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ => hF p q r)
            (Finset.mem_univ c)))
    have h3 := htri (fun p q r => gridDiffSupNorm h 4 (fun n => w t n p q r))
      (fun _ _ _ => gridDiffSupNorm_nonneg _ _ _)
    have h4 := le_trans h1 (le_trans h2 (le_trans h3 hsup4))
    dsimp only [R_cut]; linarith
  have hmat_t_cont : ∀ m : Grid3 N, Continuous (fun t : ℝ => matL1Norm4 (w t m 0 - etaMat4)) := by
    intro m; dsimp only [matL1Norm4]
    refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
    simp only [Matrix.sub_apply]
    exact (((hw_cd m 0 μ ν).continuous).sub continuous_const).abs
  have hE8_contAt : ∀ t₀ : ℝ,
      (∀ m : Grid3 N, matL1Norm4 (w t₀ m 0 - etaMat4) ≤ 1 / 10) →
      ContinuousAt (fun t => gridWaveEnergy h k_b (w t)) t₀ := by
    intro t₀ ht₀
    dsimp only [gridWaveEnergy]
    refine tendsto_finsetSum _ fun γ _ => tendsto_finsetSum _ fun μ _ =>
      tendsto_finsetSum _ fun ν _ => ?_
    refine continuousAt_const.mul (tendsto_finsetSum _ fun m _ => ?_)
    have hnear_m : matL1Norm4 (symPart4 (w t₀ m 0) - etaMat4) ≤ 1 / 5 := by
      rw [symPart4_eq_self (hw_sym t₀ m 0)]; exact le_trans (ht₀ m) (by norm_num)
    have hdet_ne : (w t₀ m 0).det ≠ 0 := by
      have h := (near_etaMat4_invertible_and_inv_bound hnear_m).2.1
      rw [symPart4_eq_self (hw_sym t₀ m 0)] at h
      exact h.ne
    have hinv_contAt : ∀ p q : Fin 4, ContinuousAt (fun t => (w t m 0)⁻¹ p q) t₀ := by
      intro p q
      have hdet_c : ∀ A : ℝ → Matrix (Fin 4) (Fin 4) ℝ,
          (∀ i j, Continuous (fun t => A t i j)) → Continuous (fun t => (A t).det) := by
        intro A hA
        have hfn : (fun t => (A t).det) =
            fun t => ∑ σ : Equiv.Perm (Fin 4),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, A t (σ i) i := by
          funext t; rw [Matrix.det_apply]
          exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hfn]
        refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
        have hpr : ∀ S : Finset (Fin 4), Continuous (fun t => ∏ i ∈ S, A t (σ i) i) := by
          intro S; induction S using Finset.induction_on with
          | empty => simp [continuous_const]
          | @insert i S hi ih => simp_rw [Finset.prod_insert hi]; exact (hA _ _).mul ih
        exact hpr Finset.univ
      have hfn : (fun t => (w t m 0)⁻¹ p q) =
          fun t => ((w t m 0).det)⁻¹ * ((w t m 0).updateRow q (Pi.single p 1)).det := by
        funext t
        rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
          Matrix.adjugate_apply]
      rw [hfn]
      refine ((hdet_c _ fun i j => (hw_cd m 0 i j).continuous).continuousAt.inv₀ hdet_ne).mul ?_
      refine (hdet_c _ fun i j => ?_).continuousAt
      by_cases hi : i = q
      · simp [Matrix.updateRow_apply, hi, continuous_const]
      · simp [Matrix.updateRow_apply, hi, (hw_cd m 0 i j).continuous]
    have hA0_contAt : ∀ a b : Fin 5, ContinuousAt (fun t => redWaveA0 (w t m 0) a b) t₀ := by
      intro a b
      have hsym_all : ∀ t : ℝ, symPart4 (w t m 0) = w t m 0 := fun t => symPart4_eq_self (hw_sym t m 0)
      by_cases h00 : a = 0 ∧ b = 0
      · have hfn : (fun t => redWaveA0 (w t m 0) a b) = fun _ => 1 := by
          funext t; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00.1, h00.2]
        rw [hfn]; exact continuousAt_const
      · by_cases h11 : a = 1 ∧ b = 1
        · have hfn : (fun t => redWaveA0 (w t m 0) a b) = fun t => - (w t m 0)⁻¹ 0 0 := by
            funext t; dsimp only [redWaveA0, Matrix.of_apply]; rw [hsym_all t]; simp [h11.1, h11.2]
          rw [hfn]; exact (hinv_contAt 0 0).neg
        · by_cases ha2 : 2 ≤ a.val
          · by_cases hb2 : 2 ≤ b.val
            · have hfn : (fun t => redWaveA0 (w t m 0) a b) =
                  fun t => (w t m 0)⁻¹ (spatialIdx4 ⟨a.val - 2, by omega⟩)
                    (spatialIdx4 ⟨b.val - 2, by omega⟩) := by
                funext t; dsimp only [redWaveA0, Matrix.of_apply]; rw [hsym_all t]
                simp [h00, h11, ha2, hb2]
              rw [hfn]; exact hinv_contAt _ _
            · have hfn : (fun t => redWaveA0 (w t m 0) a b) = fun _ => 0 := by
                funext t; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2, hb2]
              rw [hfn]; exact continuousAt_const
          · have hfn : (fun t => redWaveA0 (w t m 0) a b) = fun _ => 0 := by
              funext t; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2]
            rw [hfn]; exact continuousAt_const
    have hv_cont : ∀ c : Fin 5,
        Continuous (fun t => gridIterFwdDiff h γ (fun n => w t n c μ ν) m) := by
      intro c
      have hgen : ∀ (β : List (Fin 3)) (n : Grid3 N),
          Continuous (fun t => gridIterFwdDiff h β (fun q => w t q c μ ν) n) := by
        intro β; induction β with
        | nil => intro n; exact (hw_cd n c μ ν).continuous
        | cons i β ih =>
            intro n; dsimp only [gridIterFwdDiff, gridFwdDiff]
            exact ((ih (n + gridBasis3 N i)).sub (ih n)).div_const h
      exact hgen γ m
    dsimp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun a _ => (hv_cont a).continuousAt.mul
      (tendsto_finsetSum _ fun b _ => (hA0_contAt a b).mul (hv_cont b).continuousAt)
  have hboot_improve : ∀ {a b : ℝ},
      s₀ - δ_life ≤ a → a ≤ s₀ → s₀ ≤ b → b ≤ s₀ + δ_life →
      (∀ t ∈ Icc a b, (∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 10) ∧
        gridWaveEnergy h k_b (w t) ≤ B_8) →
      ∀ t ∈ Icc a b, (∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 15) ∧
        gridWaveEnergy h k_b (w t) ≤ (3 / 4 : ℝ) * B_8 := by
    intro a b ha hs₀a hbs₀ hb hall t ht
    have hI_rad : ∀ τ ∈ Icc a b, τ ∈ Icc (s₀ - D.r_u / 2) (s₀ + D.r_u / 2) :=
      fun τ hτ => ⟨by linarith [hτ.1, ha, hδ_le_ru, D.hru_pos],
        by linarith [hτ.2, hb, hδ_le_ru, D.hru_pos]⟩
    have hI_slab : ∀ τ ∈ Icc a b, τ ∈ Icc (-T_slab) T_slab :=
      fun τ hτ => ⟨by dsimp only [T_slab]; linarith [hτ.1, ha, hs₀.1, hδ_le_ru, D.hru_pos],
        by dsimp only [T_slab]; linarith [hτ.2, hb, hs₀.2, hδ_le_ru, D.hru_pos]⟩
    have hode_ab : ∀ τ ∈ Icc a b, ∀ m c α β,
        HasDerivAt (fun r => w r m c α β) (gridWaveRHS D.P_box N P τ (w τ) m c α β) τ := by
      intro τ hτ
      obtain ⟨_, hcut_τ⟩ := hball_implies_sup τ (hall τ hτ).1 (hall τ hτ).2
      exact hw_ode τ (hI_rad τ hτ) (hall τ hτ).1 hcut_τ
    have hmet_t : ∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 15 := by
      intro m
      have hentry_diff : ∀ α β : Fin 4, |w t m 0 α β - w s₀ m 0 α β| ≤ δ_life * B_sup8 := by
        intro α β
        have hd_p : ∀ τ ∈ Icc a b,
            HasDerivAt (fun r => w r m 0 α β) (w τ m 1 α β) τ ∧ |w τ m 1 α β| ≤ B_sup8 := by
          intro τ hτ
          have hd := hode_ab τ hτ m 0 α β
          have hn5 : matL1Norm4 (symPart4 (w τ m 0) - etaMat4) ≤ 1 / 5 := by
            rw [symPart4_eq_self (hw_sym τ m 0)]; exact le_trans ((hall τ hτ).1 m) (by norm_num)
          rw [gridWaveRHS_slot_zero P τ hn5, symPart4_eq_self (hw_sym τ m 1)] at hd
          obtain ⟨hsup4_τ, _⟩ := hball_implies_sup τ (hall τ hτ).1 (hall τ hτ).2
          have hp1 : |w τ m 1 α β| ≤ gridSupNorm (fun n => w τ n 1 α β) := abs_le_gridSupNorm (fun n => w τ n 1 α β) m
          have hp2 : gridSupNorm (fun n => w τ n 1 α β) ≤ gridDiffSupNorm h 4 (fun n => w τ n 1 α β) :=
            Finset.single_le_sum
              (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun n => w τ n 1 α β)))
              (fun _ _ => gridSupNorm_nonneg _) (mem_multiIndicesUpTo3_iff.mpr (show ([] : List (Fin 3)).length ≤ 4 from Nat.zero_le 4))
          have htri : ∀ (F : Fin 5 → Fin 4 → Fin 4 → ℝ), (∀ p q r, 0 ≤ F p q r) →
              F 1 α β ≤ ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 4, F p q r := fun F hF =>
            le_trans (Finset.single_le_sum (f := fun r => F 1 α r) (fun r _ => hF 1 α r) (Finset.mem_univ β))
              (le_trans (Finset.single_le_sum (f := fun q => ∑ r, F 1 q r)
                (fun q _ => Finset.sum_nonneg fun r _ => hF 1 q r) (Finset.mem_univ α))
                (Finset.single_le_sum (f := fun p => ∑ q, ∑ r, F p q r)
                  (fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ => hF p q r)
                  (Finset.mem_univ 1)))
          have hp3 := htri (fun p q r => gridDiffSupNorm h 4 (fun n => w τ n p q r))
            (fun _ _ _ => gridDiffSupNorm_nonneg _ _ _)
          exact ⟨hd, le_trans hp1 (le_trans hp2 (le_trans hp3 hsup4_τ))⟩
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r => w r m 0 α β) (C := B_sup8) (s := Icc a b)
          (fun τ hτ => (hd_p τ hτ).1.hasDerivWithinAt)
          (fun τ hτ => by rw [Real.norm_eq_abs]; exact (hd_p τ hτ).2)
          (convex_Icc a b) ⟨hs₀a, hbs₀⟩ ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
        have hdist : |t - s₀| ≤ δ_life := abs_le.mpr ⟨by linarith [ht.1, ha], by linarith [ht.2, hb]⟩
        calc |w t m 0 α β - w s₀ m 0 α β|
            ≤ B_sup8 * |t - s₀| := hmv
          _ ≤ B_sup8 * δ_life := mul_le_mul_of_nonneg_left hdist hBsup8_pos.le
          _ = δ_life * B_sup8 := mul_comm _ _
      have hs0_near : matL1Norm4 (w s₀ m 0 - etaMat4) ≤ 1 / 100 := by
        have heq : w s₀ m 0 = D.g_bar (mkSpacetimePt4 s₀ (gridPoint3 D.P_box N m)) := by
          rw [hw_s0]; ext α β; dsimp only [gridWaveInit, Matrix.of_apply]; simp
        rw [heq]; exact D.hg_bar_near_mink _
      have hdiff_l1 : matL1Norm4 (w t m 0 - w s₀ m 0) ≤ 16 * (δ_life * B_sup8) := by
        dsimp only [matL1Norm4]
        calc ∑ α : Fin 4, ∑ β : Fin 4, |(w t m 0 - w s₀ m 0) α β|
            ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, (δ_life * B_sup8) :=
              Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hentry_diff α β
          _ = 16 * (δ_life * B_sup8) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have htri_l1 : matL1Norm4 (w t m 0 - etaMat4) ≤
          matL1Norm4 (w t m 0 - w s₀ m 0) + matL1Norm4 (w s₀ m 0 - etaMat4) := by
        have heq : w t m 0 - etaMat4 = (w t m 0 - w s₀ m 0) + (w s₀ m 0 - etaMat4) := by
          ext α β; simp
        rw [heq]; exact matL1Norm4_add_le _ _
      linarith [htri_l1, hdiff_l1, hs0_near, hδ_metric]
    refine ⟨hmet_t, ?_⟩
    have hd_E8 : ∀ τ : {x // x ∈ Icc a b}, ∃ E' : ℝ,
        HasDerivAt (fun r => gridWaveEnergy h k_b (w r)) E' τ.1 ∧ |E'| ≤ Ψ_8 := by
      intro ⟨τ, hτ⟩
      obtain ⟨hsup4_τ, _⟩ := hball_implies_sup τ (hall τ hτ).1 (hall τ hτ).2
      have hsup_max : gridWaveStateSupSum h (max 1 ((8 + 1) / 2)) (w τ) ≤ B_sup8 := by
        rwa [show max 1 ((8 + 1) / 2) = 4 by decide]
      obtain ⟨E', hdE', hE'_le⟩ := hE8_deriv N τ (hI_slab τ hτ) w hw_sym
        (fun m => le_trans ((hall τ hτ).1 m) (by norm_num)) hsup_max (hode_ab τ hτ)
      have hdE'_kb : HasDerivAt (fun r => gridWaveEnergy h k_b (w r)) E' τ := by
        rwa [hk_b_eq]
      have hE_kb_eq : gridWaveEnergy h 8 (w τ) = gridWaveEnergy h k_b (w τ) := by
        rw [hk_b_eq]
      rw [hE_kb_eq] at hE'_le
      refine ⟨E', hdE'_kb, le_trans hE'_le ?_⟩
      dsimp only [Ψ_8]
      have h1 : 1 + gridWaveEnergy h k_b (w τ) ≤ 1 + B_8 := by linarith [(hall τ hτ).2]
      have hm := mul_le_mul_of_nonneg_left h1 hCE8_nn
      nlinarith [hB8_pos]
    choose E8'_fn hE8'_d hE8'_le using hd_E8
    classical
    let E8'_ext : ℝ → ℝ := fun τ => if hτ : τ ∈ Icc a b then E8'_fn ⟨τ, hτ⟩ else 0
    have hmv_E := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => gridWaveEnergy h k_b (w r)) (f' := E8'_ext) (C := Ψ_8) (s := Icc a b)
      (fun τ hτ => by dsimp only [E8'_ext]; simp only [hτ, ↓reduceDIte]; exact (hE8'_d ⟨τ, hτ⟩).hasDerivWithinAt)
      (fun τ hτ => by dsimp only [E8'_ext]; simp only [hτ, ↓reduceDIte]; rw [Real.norm_eq_abs]; exact hE8'_le ⟨τ, hτ⟩)
      (convex_Icc a b) ⟨hs₀a, hbs₀⟩ ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv_E
    have hdist : |t - s₀| ≤ δ_life := abs_le.mpr ⟨by linarith [ht.1, ha], by linarith [ht.2, hb]⟩
    have hdiff_E : gridWaveEnergy h k_b (w t) - gridWaveEnergy h k_b (w s₀) ≤ δ_life * Ψ_8 := by
      have h1 := le_trans (le_abs_self _) hmv_E
      have h2 := mul_le_mul_of_nonneg_left hdist hΨ8_pos.le
      linarith
    have hs0_E : gridWaveEnergy h k_b (w s₀) ≤ B_8 / 4 := by
      rw [hk_b_eq, hw_s0]
      have hs0_T : s₀ ∈ Icc (-T_slab) T_slab := ⟨by dsimp only [T_slab]; linarith [hs₀.1, D.hru_pos],
        by dsimp only [T_slab]; linarith [hs₀.2, D.hru_pos]⟩
      have hi := hE_init_bd 8 N s₀ hs0_T
      dsimp only [B_8]; linarith
    linarith [hdiff_E, hs0_E, hδ_Ψ, hB8_pos]
  have hs0_init_ok : (∀ m : Grid3 N, matL1Norm4 (w s₀ m 0 - etaMat4) ≤ 1 / 15) ∧
      gridWaveEnergy h k_b (w s₀) ≤ (3 / 4 : ℝ) * B_8 := by
    refine ⟨fun m => ?_, ?_⟩
    · have heq : w s₀ m 0 = D.g_bar (mkSpacetimePt4 s₀ (gridPoint3 D.P_box N m)) := by
        rw [hw_s0]; ext α β; dsimp only [gridWaveInit, Matrix.of_apply]; simp
      rw [heq]; exact le_trans (D.hg_bar_near_mink _) (by norm_num)
    · rw [hk_b_eq, hw_s0]
      have hs0_T : s₀ ∈ Icc (-T_slab) T_slab := ⟨by dsimp only [T_slab]; linarith [hs₀.1, D.hru_pos],
        by dsimp only [T_slab]; linarith [hs₀.2, D.hru_pos]⟩
      have hi := hE_init_bd 8 N s₀ hs0_T
      dsimp only [B_8]; linarith [hB8_pos]
  have hopen_step : ∀ t₁ : ℝ,
      (∀ m : Grid3 N, matL1Norm4 (w t₁ m 0 - etaMat4) ≤ 1 / 15) →
      gridWaveEnergy h k_b (w t₁) ≤ (3 / 4 : ℝ) * B_8 →
      ∃ ε > 0, ∀ t, |t - t₁| < ε →
        (∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 10) ∧
        gridWaveEnergy h k_b (w t) ≤ B_8 := by
    intro t₁ hm₁ hE₁
    have hev_m : ∀ᶠ t in nhds t₁, ∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) < 1 / 10 := by
      have hfin : ∀ (S : Finset (Grid3 N)),
          ∀ᶠ t in nhds t₁, ∀ m ∈ S, matL1Norm4 (w t m 0 - etaMat4) < 1 / 10 := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => exact Filter.Eventually.of_forall fun _ _ hm => (Finset.notMem_empty _ hm).elim
        | @insert m S _ ih =>
            have hlt : matL1Norm4 (w t₁ m 0 - etaMat4) < 1 / 10 :=
              lt_of_le_of_lt (hm₁ m) (by norm_num)
            filter_upwards [(hmat_t_cont m).continuousAt.eventually (gt_mem_nhds hlt), ih]
              with t htm htS n hn
            rcases Finset.mem_insert.mp hn with rfl | hnS
            · exact htm
            · exact htS n hnS
      filter_upwards [hfin Finset.univ] with t ht m using ht m (Finset.mem_univ m)
    have hev_E : ∀ᶠ t in nhds t₁, gridWaveEnergy h k_b (w t) < B_8 := by
      have hlt : gridWaveEnergy h k_b (w t₁) < B_8 :=
        lt_of_le_of_lt hE₁ (mul_lt_of_lt_one_left hB8_pos (by norm_num))
      have hm1_10 : ∀ m : Grid3 N, matL1Norm4 (w t₁ m 0 - etaMat4) ≤ 1 / 10 :=
        fun m => le_trans (hm₁ m) (by norm_num)
      exact Filter.Tendsto.eventually (hE8_contAt t₁ hm1_10) (gt_mem_nhds hlt)
    cases Metric.eventually_nhds_iff_ball.mp (hev_m.and hev_E) with
    | intro ε hε_rest =>
      cases hε_rest with
      | intro hε_pos hε =>
        refine ⟨ε, hε_pos, fun t ht => ?_⟩
        have htb : t ∈ Metric.ball t₁ ε := by rwa [Metric.mem_ball, Real.dist_eq]
        exact ⟨fun m => ((hε t htb).1 m).le, (hε t htb).2.le⟩
  have hfwd : ∀ s ∈ Icc s₀ (s₀ + δ_life),
      (∀ m : Grid3 N, matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 10) ∧
      gridWaveEnergy h k_b (w s) ≤ B_8 := by
    let S_fwd : Set ℝ := {s : ℝ | ∀ t ∈ Icc s₀ s,
      (∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 15) ∧
      gridWaveEnergy h k_b (w t) ≤ (3 / 4 : ℝ) * B_8}
    have hS_closed : IsClosed S_fwd := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro s hs_not
      have hex_bad : ∃ t ∈ Icc s₀ s,
          ¬ ((∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 15) ∧
             gridWaveEnergy h k_b (w t) ≤ (3 / 4 : ℝ) * B_8) := by
        by_contra hno; push Not at hno; exact hs_not hno
      rcases hex_bad with ⟨t, ht_I, ht_bad⟩
      by_cases hts : t < s
      · refine ⟨Ioi t, fun s' hs' hs'_in => ht_bad (hs'_in t ⟨ht_I.1, le_of_lt hs'⟩),
          isOpen_Ioi, hts⟩
      · have hteq : t = s := le_antisymm ht_I.2 (le_of_not_gt hts)
        subst hteq
        have ht_gt_s0 : s₀ < t := lt_of_le_of_ne ht_I.1 fun heq => by
          subst heq; exact ht_bad hs0_init_ok
        by_cases hmet_ok : ∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 10
        · have hbad_or : (∃ m : Grid3 N, (1 / 15 : ℝ) < matL1Norm4 (w t m 0 - etaMat4)) ∨
              (3 / 4 : ℝ) * B_8 < gridWaveEnergy h k_b (w t) := by
            by_contra hnor; push Not at hnor; exact ht_bad ⟨hnor.1, hnor.2⟩
          rcases hbad_or with ⟨m, hm_gt⟩ | hE_gt
          · let V : Set ℝ := Ioi s₀ ∩ {r : ℝ | (1 / 15 : ℝ) < matL1Norm4 (w r m 0 - etaMat4)}
            refine ⟨V, ?_, isOpen_Ioi.inter (isOpen_lt continuous_const (hmat_t_cont m)),
              ⟨ht_gt_s0, hm_gt⟩⟩
            intro s' ⟨hs'0, hs'm⟩ hs'_in
            exact not_le_of_gt hs'm ((hs'_in s' ⟨le_of_lt hs'0, le_rfl⟩).1 m)
          · have hev := (hE8_contAt t hmet_ok).eventually (lt_mem_nhds hE_gt)
            obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hev
            let V : Set ℝ := Ioi s₀ ∩ Metric.ball t η
            refine ⟨V, ?_, isOpen_Ioi.inter Metric.isOpen_ball,
              ⟨ht_gt_s0, Metric.mem_ball_self hη_pos⟩⟩
            intro s' ⟨hs'0, hs'b⟩ hs'_in
            exact not_le_of_gt (hη hs'b) ((hs'_in s' ⟨le_of_lt hs'0, le_rfl⟩).2)
        · push Not at hmet_ok
          rcases hmet_ok with ⟨m, hm_gt10⟩
          have hm_gt : (1 / 15 : ℝ) < matL1Norm4 (w t m 0 - etaMat4) := by linarith
          let V : Set ℝ := Ioi s₀ ∩ {r : ℝ | (1 / 15 : ℝ) < matL1Norm4 (w r m 0 - etaMat4)}
          refine ⟨V, ?_, isOpen_Ioi.inter (isOpen_lt continuous_const (hmat_t_cont m)),
            ⟨ht_gt_s0, hm_gt⟩⟩
          intro s' ⟨hs'0, hs'm⟩ hs'_in
          exact not_le_of_gt hs'm ((hs'_in s' ⟨le_of_lt hs'0, le_rfl⟩).1 m)
    have hsub := clopen_rel_subset_Icc (a := s₀) (b := s₀ + δ_life) (S := S_fwd)
      ⟨le_rfl, by linarith⟩
      (fun t ht => by
        have heq : t = s₀ := le_antisymm ht.2 ht.1
        subst heq; exact hs0_init_ok)
      hS_closed
      (fun s₁ ⟨hs₁_I, hs₁_S⟩ => by
        have hs1_ok := hs₁_S s₁ ⟨hs₁_I.1, le_rfl⟩
        obtain ⟨ε, hε_pos, hε⟩ := hopen_step s₁ hs1_ok.1 hs1_ok.2
        refine ⟨Metric.ball s₁ ε, Metric.isOpen_ball, Metric.mem_ball_self hε_pos, ?_⟩
        intro s₂ ⟨hs₂_I, hs₂_b⟩
        have hall_s2 : ∀ t ∈ Icc s₀ s₂,
            (∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 10) ∧
            gridWaveEnergy h k_b (w t) ≤ B_8 := by
          intro t ht
          by_cases htle : t ≤ s₁
          · have h15 := hs₁_S t ⟨ht.1, htle⟩
            exact ⟨fun m => le_trans (h15.1 m) (by norm_num), by linarith [h15.2, hB8_pos]⟩
          · have hdist : |t - s₁| < ε := by
              have hsb : |s₂ - s₁| < ε := by rwa [Metric.mem_ball, Real.dist_eq] at hs₂_b
              rw [abs_lt] at hsb ⊢
              exact ⟨by linarith, by linarith [ht.2]⟩
            exact hε t hdist
        exact hboot_improve (by linarith) le_rfl hs₂_I.1 hs₂_I.2 hall_s2)
    intro s hs_I
    have h15 := hsub hs_I s ⟨hs_I.1, le_rfl⟩
    exact ⟨fun m => le_trans (h15.1 m) (by norm_num), by linarith [h15.2, hB8_pos]⟩
  have hbwd : ∀ s ∈ Icc (s₀ - δ_life) s₀,
      (∀ m : Grid3 N, matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 10) ∧
      gridWaveEnergy h k_b (w s) ≤ B_8 := by
    let S_bwd : Set ℝ := {s : ℝ | ∀ t ∈ Icc s s₀,
      (∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 15) ∧
      gridWaveEnergy h k_b (w t) ≤ (3 / 4 : ℝ) * B_8}
    have hS_closed : IsClosed S_bwd := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro s hs_not
      have hex_bad : ∃ t ∈ Icc s s₀,
          ¬ ((∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 15) ∧
             gridWaveEnergy h k_b (w t) ≤ (3 / 4 : ℝ) * B_8) := by
        by_contra hno; push Not at hno; exact hs_not hno
      rcases hex_bad with ⟨t, ht_I, ht_bad⟩
      by_cases hst : s < t
      · refine ⟨Iio t, fun s' hs' hs'_in => ht_bad (hs'_in t ⟨le_of_lt hs', ht_I.2⟩),
          isOpen_Iio, hst⟩
      · have hteq : t = s := le_antisymm (le_of_not_gt hst) ht_I.1
        subst hteq
        have ht_lt_s0 : t < s₀ := lt_of_le_of_ne ht_I.2 fun heq => by
          subst heq; exact ht_bad hs0_init_ok
        by_cases hmet_ok : ∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 10
        · have hbad_or : (∃ m : Grid3 N, (1 / 15 : ℝ) < matL1Norm4 (w t m 0 - etaMat4)) ∨
              (3 / 4 : ℝ) * B_8 < gridWaveEnergy h k_b (w t) := by
            by_contra hnor; push Not at hnor; exact ht_bad ⟨hnor.1, hnor.2⟩
          rcases hbad_or with ⟨m, hm_gt⟩ | hE_gt
          · let V : Set ℝ := Iio s₀ ∩ {r : ℝ | (1 / 15 : ℝ) < matL1Norm4 (w r m 0 - etaMat4)}
            refine ⟨V, ?_, isOpen_Iio.inter (isOpen_lt continuous_const (hmat_t_cont m)),
              ⟨ht_lt_s0, hm_gt⟩⟩
            intro s' ⟨hs'0, hs'm⟩ hs'_in
            exact not_le_of_gt hs'm ((hs'_in s' ⟨le_rfl, le_of_lt hs'0⟩).1 m)
          · have hev := (hE8_contAt t hmet_ok).eventually (lt_mem_nhds hE_gt)
            obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hev
            let V : Set ℝ := Iio s₀ ∩ Metric.ball t η
            refine ⟨V, ?_, isOpen_Iio.inter Metric.isOpen_ball,
              ⟨ht_lt_s0, Metric.mem_ball_self hη_pos⟩⟩
            intro s' ⟨hs'0, hs'b⟩ hs'_in
            exact not_le_of_gt (hη hs'b) ((hs'_in s' ⟨le_rfl, le_of_lt hs'0⟩).2)
        · push Not at hmet_ok
          rcases hmet_ok with ⟨m, hm_gt10⟩
          have hm_gt : (1 / 15 : ℝ) < matL1Norm4 (w t m 0 - etaMat4) := by linarith
          let V : Set ℝ := Iio s₀ ∩ {r : ℝ | (1 / 15 : ℝ) < matL1Norm4 (w r m 0 - etaMat4)}
          refine ⟨V, ?_, isOpen_Iio.inter (isOpen_lt continuous_const (hmat_t_cont m)),
            ⟨ht_lt_s0, hm_gt⟩⟩
          intro s' ⟨hs'0, hs'm⟩ hs'_in
          exact not_le_of_gt hs'm ((hs'_in s' ⟨le_rfl, le_of_lt hs'0⟩).1 m)
    have hsub := clopen_rel_subset_Icc (a := s₀ - δ_life) (b := s₀) (S := S_bwd)
      ⟨by linarith, le_rfl⟩
      (fun t ht => by
        have heq : t = s₀ := le_antisymm ht.2 ht.1
        subst heq; exact hs0_init_ok)
      hS_closed
      (fun s₁ ⟨hs₁_I, hs₁_S⟩ => by
        have hs1_ok := hs₁_S s₁ ⟨le_rfl, hs₁_I.2⟩
        obtain ⟨ε, hε_pos, hε⟩ := hopen_step s₁ hs1_ok.1 hs1_ok.2
        refine ⟨Metric.ball s₁ ε, Metric.isOpen_ball, Metric.mem_ball_self hε_pos, ?_⟩
        intro s₂ ⟨hs₂_I, hs₂_b⟩
        have hall_s2 : ∀ t ∈ Icc s₂ s₀,
            (∀ m : Grid3 N, matL1Norm4 (w t m 0 - etaMat4) ≤ 1 / 10) ∧
            gridWaveEnergy h k_b (w t) ≤ B_8 := by
          intro t ht
          by_cases htle : s₁ ≤ t
          · have h15 := hs₁_S t ⟨htle, ht.2⟩
            exact ⟨fun m => le_trans (h15.1 m) (by norm_num), by linarith [h15.2, hB8_pos]⟩
          · have hdist : |t - s₁| < ε := by
              have hsb : |s₂ - s₁| < ε := by rwa [Metric.mem_ball, Real.dist_eq] at hs₂_b
              rw [abs_lt] at hsb ⊢
              exact ⟨by linarith [ht.1], by linarith⟩
            exact hε t hdist
        exact hboot_improve hs₂_I.1 hs₂_I.2 le_rfl (by linarith) hall_s2)
    intro s hs_I
    have h15 := hsub hs_I s ⟨le_rfl, hs_I.2⟩
    exact ⟨fun m => le_trans (h15.1 m) (by norm_num), by linarith [h15.2, hB8_pos]⟩
  have hall_I : ∀ s ∈ Icc (s₀ - δ_life) (s₀ + δ_life),
      (∀ m : Grid3 N, matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 10) ∧
      gridWaveEnergy h k_b (w s) ≤ B_8 := by
    intro s hs_I
    by_cases hge : s₀ ≤ s
    · exact hfwd s ⟨hge, hs_I.2⟩
    · exact hbwd s ⟨hs_I.1, le_of_not_ge hge⟩
  have hode_I : ∀ s ∈ Icc (s₀ - δ_life) (s₀ + δ_life),
      ∀ (m : Grid3 N) (c : Fin 5) (α β : Fin 4),
        HasDerivAt (fun t => w t m c α β) (gridWaveRHS D.P_box N P s (w s) m c α β) s := by
    intro s hs_I
    have hrad : s ∈ Icc (s₀ - D.r_u / 2) (s₀ + D.r_u / 2) :=
      ⟨by linarith [hs_I.1, hδ_le_ru, D.hru_pos], by linarith [hs_I.2, hδ_le_ru, D.hru_pos]⟩
    obtain ⟨_, hcut_s⟩ := hball_implies_sup s (hall_I s hs_I).1 (hall_I s hs_I).2
    exact hw_ode s hrad (hall_I s hs_I).1 hcut_s
  have hall_I8 : ∀ s ∈ Icc (s₀ - δ_life) (s₀ + δ_life),
      (∀ m : Grid3 N, matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 10) ∧
      gridWaveEnergy h 8 (w s) ≤ B_8 := by
    intro s hs_I
    have hkb := hall_I s hs_I
    rw [hk_b_eq] at hkb
    exact hkb
  have hhigher_bd : ∀ (j : ℕ), ∀ s ∈ Icc (s₀ - δ_life) (s₀ + δ_life),
      gridWaveEnergy h (8 + j) (w s) ≤ M_higher j := by
    intro j
    induction j with
    | zero =>
        intro s hs_I
        exact (hall_I8 s hs_I).2
    | succ j ih =>
        let r_j : ℕ := max 1 (((8 + j + 1) + 1) / 2)
        let B_sup_j : ℝ :=
          stateSupFromEnergyConst D.P_box r_j (8 + j) * Real.sqrt (1 + max 0 (M_higher j))
        have hr_le : r_j + 3 ≤ 8 + j := by dsimp only [r_j]; omega
        have hd_Ej : ∀ t ∈ Icc (s₀ - δ_life) (s₀ + δ_life),
            ∃ E' : ℝ,
              HasDerivAt (fun τ => gridWaveEnergy h (8 + j + 1) (w τ)) E' t ∧
              |E'| ≤ C_Ek_fn (8 + j + 1) B_sup_j * (1 + gridWaveEnergy h (8 + j + 1) (w t)) := by
          intro t ht_I
          have ht_T : t ∈ Icc (-T_slab) T_slab :=
            ⟨by dsimp only [T_slab]; linarith [ht_I.1, hs₀.1, hδ_le_ru, D.hru_pos],
             by dsimp only [T_slab]; linarith [ht_I.2, hs₀.2, hδ_le_ru, D.hru_pos]⟩
          have hn5 : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w t m 0) - etaMat4) ≤ 1 / 5 := by
            intro m; rw [symPart4_eq_self (hw_sym t m 0)]
            exact le_trans ((hall_I8 t ht_I).1 m) (by norm_num)
          have hsup_t : gridWaveStateSupSum h r_j (w t) ≤ B_sup_j := by
            have h1 := gridWaveStateSupSum_le_of_energy hP_pos hr_le hn5
            dsimp only at h1
            refine le_trans h1 ?_
            dsimp only [B_sup_j]
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
              (stateSupFromEnergyConst_pos hP_pos r_j (8 + j)).le
            have hih := ih t ht_I
            have hle_m : M_higher j ≤ max 0 (M_higher j) := le_max_right _ _
            linarith
          exact hCEk_deriv (8 + j + 1) B_sup_j N t ht_T w hw_sym
            (fun m => le_trans ((hall_I8 t ht_I).1 m) (by norm_num)) hsup_t (hode_I t ht_I)
        choose Ej'_fn hEj'_d hEj'_le using fun (t : {x // x ∈ Icc (s₀ - δ_life) (s₀ + δ_life)}) =>
          hd_Ej t.1 t.2
        classical
        let f'_ext : ℝ → ℝ := fun t =>
          if ht : t ∈ Icc (s₀ - δ_life) (s₀ + δ_life) then Ej'_fn ⟨t, ht⟩ else 0
        intro s hs_I
        have hgron := two_sided_linear_gronwall_Icc hδ_pos.le
          (hCEk_nn (8 + j + 1) B_sup_j)
          (f := fun τ => gridWaveEnergy h (8 + j + 1) (w τ))
          (f' := f'_ext)
          (fun t ht => by dsimp only [f'_ext]; simp only [ht, ↓reduceDIte]; exact hEj'_d ⟨t, ht⟩)
          (fun t ht => by dsimp only [f'_ext]; simp only [ht, ↓reduceDIte]; exact hEj'_le ⟨t, ht⟩)
          hs_I
        have hs0_E : gridWaveEnergy h (8 + j + 1) (w s₀) ≤ E_init_fn (8 + j + 1) := by
          rw [hw_s0]
          have hs0_T : s₀ ∈ Icc (-T_slab) T_slab :=
            ⟨by dsimp only [T_slab]; linarith [hs₀.1, D.hru_pos],
             by dsimp only [T_slab]; linarith [hs₀.2, D.hru_pos]⟩
          exact hE_init_bd (8 + j + 1) N s₀ hs0_T
        have hm := mul_le_mul_of_nonneg_left
          (by linarith [hs0_E] : 1 + gridWaveEnergy h (8 + j + 1) (w s₀) ≤ 1 + E_init_fn (8 + j + 1))
          (Real.exp_pos (C_Ek_fn (8 + j + 1) B_sup_j * δ_life)).le
        exact le_trans hgron hm
  refine ⟨w, hw_s0, hw_sym, hw_cd, fun s hs_I => (hall_I8 s hs_I).1, hode_I, ?_⟩
  intro k s hs_I
  dsimp only [M_energy]
  by_cases hk8 : k ≤ 8
  · simp only [hk8, ↓reduceIte]
    have hn5 : ∀ m : Grid3 N, matL1Norm4 (symPart4 (w s m 0) - etaMat4) ≤ 1 / 5 := by
      intro m; rw [symPart4_eq_self (hw_sym s m 0)]
      exact le_trans ((hall_I8 s hs_I).1 m) (by norm_num)
    exact le_trans (gridWaveEnergy_mono hh_pos.le hk8 hn5) (hall_I8 s hs_I).2
  · simp only [hk8, ↓reduceIte]
    have hkeq : k = 8 + (k - 8) := by omega
    conv_lhs => rw [hkeq]
    exact hhigher_bd (k - 8) s hs_I


/-! ## Section 5C. Periodic Trilinear Interpolation, Compactness, and Continuum Smooth Limit -/

/-- 1D periodic forward difference on `ZMod N` with step `h`. -/
def fwdDiff1D (h : ℝ) {N : ℕ} (f : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  (f (j + 1) - f j) / h

/-- 1D periodic piecewise-linear interpolation on `[-P_box, P_box)` with period `2 * P_box`. -/
def interp1D (P_box : ℝ) (N : ℕ) (f : ZMod N → ℝ) (t : ℝ) : ℝ :=
  let h : ℝ := 2 * P_box / (N : ℝ)
  let u : ℝ := (t + P_box) / h
  let q : ℤ := Int.floor u
  let θ : ℝ := u - (q : ℝ)
  (1 - θ) * f (q : ZMod N) + θ * f (((q + 1 : ℤ) : ZMod N))

private lemma interp1D_linear (P_box : ℝ) (N : ℕ) (a b : ℝ)
    (f g : ZMod N → ℝ) (t : ℝ) :
    interp1D P_box N (fun j => a * f j + b * g j) t =
      a * interp1D P_box N f t + b * interp1D P_box N g t := by
  dsimp only [interp1D]
  ring

private lemma interp1D_const (P_box : ℝ) (N : ℕ) (c : ℝ) (t : ℝ) :
    interp1D P_box N (fun _ => c) t = c := by
  dsimp only [interp1D]
  ring

private lemma interp1D_abs_le (P_box : ℝ) (N : ℕ) (f : ZMod N → ℝ) {M : ℝ}
    (hf : ∀ j : ZMod N, |f j| ≤ M) (t : ℝ) :
    |interp1D P_box N f t| ≤ M := by
  dsimp only [interp1D]
  set u : ℝ := (t + P_box) / (2 * P_box / (N : ℝ))
  set q : ℤ := Int.floor u
  set θ : ℝ := u - (q : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le u)
  have hθ1 : θ ≤ 1 := by linarith [(Int.lt_floor_add_one u).le]
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hf 0)
  calc |(1 - θ) * f (q : ZMod N) + θ * f (((q + 1 : ℤ) : ZMod N))|
      ≤ |(1 - θ) * f (q : ZMod N)| + |θ * f (((q + 1 : ℤ) : ZMod N))| := abs_add_le _ _
    _ = (1 - θ) * |f (q : ZMod N)| + θ * |f (((q + 1 : ℤ) : ZMod N))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * M + θ * M :=
        add_le_add (mul_le_mul_of_nonneg_left (hf _) h1θ)
          (mul_le_mul_of_nonneg_left (hf _) hθ0)
    _ = M := by ring

private lemma interp1D_periodic {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (t : ℝ) :
    interp1D P_box N f (t + 2 * P_box) = interp1D P_box N f t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < 2 * P_box / (N : ℝ) := div_pos (by positivity) hN_pos
  dsimp only [interp1D]
  have hu_shift : (t + 2 * P_box + P_box) / (2 * P_box / (N : ℝ)) =
      (t + P_box) / (2 * P_box / (N : ℝ)) + ((N : ℤ) : ℝ) := by
    push_cast
    field_simp [hh_pos.ne', hN_pos.ne', hP_box.ne']
    ring
  rw [hu_shift, Int.floor_add_intCast]
  set u : ℝ := (t + P_box) / (2 * P_box / (N : ℝ))
  set q : ℤ := Int.floor u
  have hθ_eq : u + ((N : ℤ) : ℝ) - ((q + (N : ℤ) : ℤ) : ℝ) = u - (q : ℝ) := by
    push_cast; ring
  have hcast1 : ((q + (N : ℤ) : ℤ) : ZMod N) = (q : ZMod N) := by
    push_cast; simp
  have hcast2 : (((q + (N : ℤ) + 1 : ℤ)) : ZMod N) = (((q + 1 : ℤ) : ZMod N)) := by
    push_cast; simp
  rw [hθ_eq, hcast1, hcast2]

private lemma interp1D_at_node {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (k : ZMod N) :
    interp1D P_box N f (-P_box + (2 * P_box / (N : ℝ)) * (k.val : ℝ)) = f k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < 2 * P_box / (N : ℝ) := div_pos (by positivity) hN_pos
  dsimp only [interp1D]
  have hu : (-P_box + (2 * P_box / (N : ℝ)) * (k.val : ℝ) + P_box) /
      (2 * P_box / (N : ℝ)) = ((k.val : ℤ) : ℝ) := by
    push_cast
    field_simp [hh_pos.ne']
    ring
  rw [hu, Int.floor_intCast, sub_self, sub_zero, one_mul, zero_mul, add_zero]
  have hk : (((k.val : ℤ) : ZMod N)) = k := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hk]

private lemma interp1D_sub_floor {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (f : ZMod N → ℝ) {L : ℝ}
    (hL : ∀ j : ZMod N, |fwdDiff1D (2 * P_box / (N : ℝ)) f j| ≤ L) (t : ℝ) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    let q : ℤ := Int.floor ((t + P_box) / h)
    |interp1D P_box N f t - f (q : ZMod N)| ≤ h * L := by
  intro h q
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  dsimp only [interp1D]
  set u : ℝ := (t + P_box) / h
  have hq_eq : Int.floor u = q := rfl
  rw [hq_eq]
  set θ : ℝ := u - (q : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le u)
  have hθ1 : θ ≤ 1 := by linarith [(Int.lt_floor_add_one u).le]
  have hcast : (((q + 1 : ℤ) : ZMod N)) = (q : ZMod N) + 1 := by push_cast; rfl
  have hid : (1 - θ) * f (q : ZMod N) + θ * f (((q + 1 : ℤ) : ZMod N)) - f (q : ZMod N) =
      θ * (h * fwdDiff1D h f (q : ZMod N)) := by
    rw [hcast]; dsimp only [fwdDiff1D]
    field_simp [hh_pos.ne']; ring
  rw [hid, abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg hh_pos.le]
  have hL_nn : 0 ≤ L := le_trans (abs_nonneg _) (hL 0)
  calc θ * (h * |fwdDiff1D h f (q : ZMod N)|)
      ≤ 1 * (h * L) :=
        mul_le_mul hθ1 (mul_le_mul_of_nonneg_left (hL _) hh_pos.le)
          (mul_nonneg hh_pos.le (abs_nonneg _)) zero_le_one
    _ = h * L := one_mul _

/-- Global Lipschitz bound for `interp1D`: `|interp1D f t₂ - interp1D f t₁| ≤ L * |t₂ - t₁|`
whenever `|fwdDiff1D h f j| ≤ L` for all `j : ZMod N`. -/
private lemma interp1D_lipschitz {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (f : ZMod N → ℝ) {L : ℝ}
    (hL : ∀ j : ZMod N, |fwdDiff1D (2 * P_box / (N : ℝ)) f j| ≤ L) (t₁ t₂ : ℝ) :
    |interp1D P_box N f t₂ - interp1D P_box N f t₁| ≤ L * |t₂ - t₁| := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let h : ℝ := 2 * P_box / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hL_nn : 0 ≤ L := le_trans (abs_nonneg _) (hL 0)
  have hstep : ∀ j : ZMod N, |f (j + 1) - f j| ≤ h * L := by
    intro j
    have hd := hL j
    dsimp only [fwdDiff1D] at hd
    rw [abs_div, abs_of_nonneg hh_pos.le] at hd
    have hm := mul_le_mul_of_nonneg_left hd hh_pos.le
    have hr : h * (|f (j + 1) - f j| / h) = |f (j + 1) - f j| := by field_simp [hh_pos.ne']
    rwa [hr] at hm
  have hknot_diff : ∀ (a : ℤ) (k : ℕ),
      |f (((a + (k : ℤ) : ℤ) : ZMod N)) - f (a : ZMod N)| ≤ (k : ℝ) * (h * L) := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
        have hid : f (((a + ((k + 1 : ℕ) : ℤ) : ℤ) : ZMod N)) - f (a : ZMod N) =
            (f ((((a + (k : ℤ) : ℤ) : ZMod N) + 1)) - f (((a + (k : ℤ) : ℤ) : ZMod N))) +
            (f (((a + (k : ℤ) : ℤ) : ZMod N)) - f (a : ZMod N)) := by
          have hc : (((a + ((k + 1 : ℕ) : ℤ) : ℤ) : ZMod N)) =
              (((a + (k : ℤ) : ℤ) : ZMod N)) + 1 := by push_cast; ring
          rw [hc]; ring
        rw [hid]
        refine le_trans (abs_add_le _ _) ?_
        have hs := hstep (((a + (k : ℤ) : ℤ) : ZMod N))
        have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hk1]; linarith
  have hord : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
      |interp1D P_box N f s₂ - interp1D P_box N f s₁| ≤ L * (s₂ - s₁) := by
    intro s₁ s₂ hle
    let u₁ : ℝ := (s₁ + P_box) / h
    let u₂ : ℝ := (s₂ + P_box) / h
    have hu_le : u₁ ≤ u₂ := div_le_div_of_nonneg_right (by linarith) hh_pos.le
    have hu_diff : u₂ - u₁ = (s₂ - s₁) / h := by
      dsimp only [u₁, u₂]; ring
    let q₁ : ℤ := Int.floor u₁
    let q₂ : ℤ := Int.floor u₂
    have hq_le : q₁ ≤ q₂ := Int.floor_mono hu_le
    let θ₁ : ℝ := u₁ - (q₁ : ℝ)
    let θ₂ : ℝ := u₂ - (q₂ : ℝ)
    have hi₁ : interp1D P_box N f s₁ =
        (1 - θ₁) * f (q₁ : ZMod N) + θ₁ * f (((q₁ + 1 : ℤ) : ZMod N)) := rfl
    have hi₂ : interp1D P_box N f s₂ =
        (1 - θ₂) * f (q₂ : ZMod N) + θ₂ * f (((q₂ + 1 : ℤ) : ZMod N)) := rfl
    rw [hi₁, hi₂]
    have hθ₁_0 : 0 ≤ θ₁ := sub_nonneg.mpr (Int.floor_le u₁)
    have hθ₁_1 : θ₁ ≤ 1 := by linarith [(Int.lt_floor_add_one u₁).le]
    have hθ₂_0 : 0 ≤ θ₂ := sub_nonneg.mpr (Int.floor_le u₂)
    by_cases hq_eq : q₁ = q₂
    · rw [← hq_eq]
      have halg :
          ((1 - θ₂) * f (q₁ : ZMod N) + θ₂ * f (((q₁ + 1 : ℤ) : ZMod N))) -
          ((1 - θ₁) * f (q₁ : ZMod N) + θ₁ * f (((q₁ + 1 : ℤ) : ZMod N))) =
          (u₂ - u₁) * (f ((q₁ : ZMod N) + 1) - f (q₁ : ZMod N)) := by
        have hc : (((q₁ + 1 : ℤ) : ZMod N)) = (q₁ : ZMod N) + 1 := by push_cast; rfl
        rw [hc]; dsimp only [θ₁, θ₂]
        have hq12 : (q₂ : ℝ) = (q₁ : ℝ) := by exact_mod_cast hq_eq.symm
        rw [hq12]; ring
      rw [halg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu_le)]
      calc (u₂ - u₁) * |f ((q₁ : ZMod N) + 1) - f (q₁ : ZMod N)|
          ≤ (u₂ - u₁) * (h * L) :=
            mul_le_mul_of_nonneg_left (hstep _) (sub_nonneg.mpr hu_le)
        _ = L * (s₂ - s₁) := by rw [hu_diff]; field_simp [hh_pos.ne']
    · have hq_lt : q₁ + 1 ≤ q₂ := by omega
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hq_lt)
      have hq₂_eq : q₂ = (q₁ + 1) + (k : ℤ) := by omega
      have hsplit :
          ((1 - θ₂) * f (q₂ : ZMod N) + θ₂ * f (((q₂ + 1 : ℤ) : ZMod N))) -
          ((1 - θ₁) * f (q₁ : ZMod N) + θ₁ * f (((q₁ + 1 : ℤ) : ZMod N))) =
          θ₂ * (f ((q₂ : ZMod N) + 1) - f (q₂ : ZMod N)) +
          (f (q₂ : ZMod N) - f (((q₁ + 1 : ℤ) : ZMod N))) +
          (1 - θ₁) * (f ((q₁ : ZMod N) + 1) - f (q₁ : ZMod N)) := by
        have hc1 : (((q₁ + 1 : ℤ) : ZMod N)) = (q₁ : ZMod N) + 1 := by push_cast; rfl
        have hc2 : (((q₂ + 1 : ℤ) : ZMod N)) = (q₂ : ZMod N) + 1 := by push_cast; rfl
        rw [hc1, hc2]; ring
      rw [hsplit]
      have hb1 : |θ₂ * (f ((q₂ : ZMod N) + 1) - f (q₂ : ZMod N))| ≤ θ₂ * (h * L) := by
        rw [abs_mul, abs_of_nonneg hθ₂_0]
        exact mul_le_mul_of_nonneg_left (hstep _) hθ₂_0
      have hb2 : |f (q₂ : ZMod N) - f (((q₁ + 1 : ℤ) : ZMod N))| ≤ (k : ℝ) * (h * L) := by
        rw [hq₂_eq]; exact hknot_diff (q₁ + 1) k
      have hb3 : |(1 - θ₁) * (f ((q₁ : ZMod N) + 1) - f (q₁ : ZMod N))| ≤ (1 - θ₁) * (h * L) := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (hstep _) (by linarith)
      have htri3 : ∀ x1 x2 x3 : ℝ, |x1 + x2 + x3| ≤ |x1| + |x2| + |x3| :=
        fun x1 x2 x3 => le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      have htri := htri3
        (θ₂ * (f ((q₂ : ZMod N) + 1) - f (q₂ : ZMod N)))
        (f (q₂ : ZMod N) - f (((q₁ + 1 : ℤ) : ZMod N)))
        ((1 - θ₁) * (f ((q₁ : ZMod N) + 1) - f (q₁ : ZMod N)))
      have hsum_u : θ₂ + (k : ℝ) + (1 - θ₁) = u₂ - u₁ := by
        dsimp only [θ₁, θ₂]
        have hq₂_r : (q₂ : ℝ) = (q₁ : ℝ) + 1 + (k : ℝ) := by exact_mod_cast hq₂_eq
        rw [hq₂_r]; ring
      calc |θ₂ * (f ((q₂ : ZMod N) + 1) - f (q₂ : ZMod N)) +
              (f (q₂ : ZMod N) - f (((q₁ + 1 : ℤ) : ZMod N))) +
              (1 - θ₁) * (f ((q₁ : ZMod N) + 1) - f (q₁ : ZMod N))|
          ≤ θ₂ * (h * L) + (k : ℝ) * (h * L) + (1 - θ₁) * (h * L) := by linarith [htri, hb1, hb2, hb3]
        _ = (θ₂ + (k : ℝ) + (1 - θ₁)) * (h * L) := by ring
        _ = L * (s₂ - s₁) := by rw [hsum_u, hu_diff]; field_simp [hh_pos.ne']
  rcases le_total t₁ t₂ with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hord t₁ t₂ hle
  · rw [abs_sub_comm (interp1D P_box N f t₂) (interp1D P_box N f t₁),
      abs_sub_comm t₂ t₁, abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hord t₂ t₁ hge

private lemma continuous_interp1D {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    Continuous (interp1D P_box N f) := by
  let h : ℝ := 2 * P_box / (N : ℝ)
  let L : ℝ := ∑ j : ZMod N, |fwdDiff1D h f j|
  have hL : ∀ j : ZMod N, |fwdDiff1D h f j| ≤ L :=
    fun j => Finset.single_le_sum (f := fun k => |fwdDiff1D h f k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (L + 1), div_pos hε (by positivity), fun t' ht' => ?_⟩
  rw [Real.dist_eq] at ht' ⊢
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlip := interp1D_lipschitz hP_box N f hL t t'
  have hm : L * |t' - t| < (L + 1) * (ε / (L + 1)) := by
    nlinarith [abs_nonneg (t' - t)]
  have hr : (L + 1) * (ε / (L + 1)) = ε := by field_simp [show (0 : ℝ) < L + 1 by positivity]
  linarith

private lemma hasDerivAt_interp1D_time (P_box : ℝ) (N : ℕ)
    {F : ℝ → ZMod N → ℝ} {F' : ZMod N → ℝ} {s : ℝ}
    (hd : ∀ j : ZMod N, HasDerivAt (fun τ => F τ j) (F' j) s) (t : ℝ) :
    HasDerivAt (fun τ => interp1D P_box N (F τ) t) (interp1D P_box N F' t) s := by
  dsimp only [interp1D]
  set θ : ℝ := (t + P_box) / (2 * P_box / (N : ℝ)) -
    (Int.floor ((t + P_box) / (2 * P_box / (N : ℝ))) : ℝ)
  set q : ℤ := Int.floor ((t + P_box) / (2 * P_box / (N : ℝ)))
  exact ((hd (q : ZMod N)).const_mul (1 - θ)).add
    ((hd (((q + 1 : ℤ) : ZMod N))).const_mul θ)

/-- 1D FTC defect bound for `interp1D`: the difference between
`interp1D P_box N f (t₀ + τ) - interp1D P_box N f t₀` and
`∫ r in 0..τ, interp1D P_box N (fwdDiff1D h f) (t₀ + r)` is `O(h * (M₁ + |τ| * M₂))`! -/
private lemma interp1D_line_integral_approx {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (f : ZMod N → ℝ) {M₁ M₂ : ℝ}
    (hM₁ : ∀ j : ZMod N, |fwdDiff1D (2 * P_box / (N : ℝ)) f j| ≤ M₁)
    (hM₂ : ∀ j : ZMod N,
      |fwdDiff1D (2 * P_box / (N : ℝ)) (fwdDiff1D (2 * P_box / (N : ℝ)) f) j| ≤ M₂)
    (t₀ τ : ℝ) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    |(interp1D P_box N f (t₀ + τ) - interp1D P_box N f t₀) -
      ∫ r in (0 : ℝ)..τ, interp1D P_box N (fwdDiff1D h f) (t₀ + r)| ≤
    h * (4 * M₁ + 2 * |τ| * M₂) := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0)
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  let df : ZMod N → ℝ := fwdDiff1D h f
  have hdf_cont : Continuous (interp1D P_box N df) := continuous_interp1D hP_box N df
  have hnonneg_case : ∀ (a d : ℝ), 0 ≤ d →
      |(interp1D P_box N f (a + d) - interp1D P_box N f a) -
        ∫ r in (0 : ℝ)..d, interp1D P_box N df (a + r)| ≤
      h * (4 * M₁ + 2 * d * M₂) := by
    intro a d hd_nn
    let K : ℕ := Nat.floor (d / h)
    have hKh_le : (K : ℝ) * h ≤ d := by
      have h1 : (K : ℝ) ≤ d / h := Nat.floor_le (div_nonneg hd_nn hh_pos.le)
      have hm := mul_le_mul_of_nonneg_right h1 hh_pos.le
      have hr : (d / h) * h = d := by field_simp [hh_pos.ne']
      rwa [hr] at hm
    have hd_lt_Kh : d < ((K : ℝ) + 1) * h := by
      have h1 : d / h < (K : ℝ) + 1 := Nat.lt_floor_add_one (d / h)
      have hm := mul_lt_mul_of_pos_right h1 hh_pos
      have hr : (d / h) * h = d := by field_simp [hh_pos.ne']
      rwa [hr] at hm
    have hrem_nn : 0 ≤ d - (K : ℝ) * h := by linarith
    have hrem_le : d - (K : ℝ) * h ≤ h := by linarith
    let q₀ : ℤ := Int.floor ((a + P_box) / h)
    have hfloor_step : ∀ m : ℕ,
        Int.floor ((a + (m : ℝ) * h + P_box) / h) = q₀ + (m : ℤ) := by
      intro m
      have heq : (a + (m : ℝ) * h + P_box) / h = (a + P_box) / h + ((m : ℤ) : ℝ) := by
        push_cast; field_simp [hh_pos.ne']; ring
      rw [heq, Int.floor_add_intCast]
    -- 1. Discrete telescope of `f`:
    have hf_tel : f (((q₀ + (K : ℤ) : ℤ) : ZMod N)) - f (q₀ : ZMod N) =
        ∑ m ∈ Finset.range K, h * df (((q₀ + (m : ℤ) : ℤ) : ZMod N)) := by
      induction K with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ← ih]
          have hc : (((q₀ + ((k + 1 : ℕ) : ℤ) : ℤ) : ZMod N)) =
              (((q₀ + (k : ℤ) : ℤ) : ZMod N)) + 1 := by push_cast; ring
          rw [hc]; dsimp only [df, fwdDiff1D]
          field_simp [hh_pos.ne']; ring
    -- 2. Split integral `0..d` into `0..(K * h)` and `(K * h)..d`:
    have hint_split : (∫ r in (0 : ℝ)..d, interp1D P_box N df (a + r)) =
        (∫ r in (0 : ℝ)..((K : ℝ) * h), interp1D P_box N df (a + r)) +
        (∫ r in ((K : ℝ) * h)..d, interp1D P_box N df (a + r)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hdf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
        ((hdf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)).symm
    -- 3. Subinterval integral comparison on `0..(K * h)`:
    have hint_K_eq : (∫ r in (0 : ℝ)..((K : ℝ) * h), interp1D P_box N df (a + r)) =
        ∑ m ∈ Finset.range K,
          ∫ r in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), interp1D P_box N df (a + r) := by
      induction K with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ← ih]
          exact (intervalIntegral.integral_add_adjacent_intervals
            ((hdf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
            ((hdf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)).symm
    have hcell_err : ∀ m ∈ Finset.range K,
        |(∫ r in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), interp1D P_box N df (a + r)) -
          h * df (((q₀ + (m : ℤ) : ℤ) : ZMod N))| ≤ 2 * h ^ 2 * M₂ := by
      intro m _
      have hlen : (((m + 1 : ℕ) : ℝ) * h) - ((m : ℝ) * h) = h := by push_cast; ring
      have hconst_int : h * df (((q₀ + (m : ℤ) : ℤ) : ZMod N)) =
          ∫ _r in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
            df (((q₀ + (m : ℤ) : ℤ) : ZMod N)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      have hint_sub := intervalIntegral.integral_sub (μ := volume)
        (f := fun r => interp1D P_box N df (a + r))
        (g := fun _ => df (((q₀ + (m : ℤ) : ℤ) : ZMod N)))
        (a := (m : ℝ) * h) (b := ((m + 1 : ℕ) : ℝ) * h)
        ((hdf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
        intervalIntegrable_const
      rw [hconst_int, ← hint_sub]
      have hpt_bd : ∀ r ∈ Set.uIoc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
          ‖interp1D P_box N df (a + r) - df (((q₀ + (m : ℤ) : ℤ) : ZMod N))‖ ≤ 2 * h * M₂ := by
        intro r hr
        have hle_m : (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h := by
          have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          exact mul_le_mul_of_nonneg_right this hh_pos.le
        rw [Set.uIoc_of_le hle_m] at hr
        rw [Real.norm_eq_abs]
        have hlip := interp1D_lipschitz hP_box N df hM₂ (a + (m : ℝ) * h) (a + r)
        have hrd : |(a + r) - (a + (m : ℝ) * h)| ≤ h := by
          rw [show (a + r) - (a + (m : ℝ) * h) = r - (m : ℝ) * h by ring,
            abs_of_nonneg (by linarith [hr.1])]
          linarith [hr.2, hlen]
        have hfl := interp1D_sub_floor hP_box N df hM₂ (a + (m : ℝ) * h)
        dsimp only at hfl
        rw [hfloor_step m] at hfl
        have htri : |interp1D P_box N df (a + r) - df (((q₀ + (m : ℤ) : ℤ) : ZMod N))| ≤
            |interp1D P_box N df (a + r) - interp1D P_box N df (a + (m : ℝ) * h)| +
            |interp1D P_box N df (a + (m : ℝ) * h) - df (((q₀ + (m : ℤ) : ℤ) : ZMod N))| := by
          have heq : interp1D P_box N df (a + r) - df (((q₀ + (m : ℤ) : ℤ) : ZMod N)) =
              (interp1D P_box N df (a + r) - interp1D P_box N df (a + (m : ℝ) * h)) +
              (interp1D P_box N df (a + (m : ℝ) * h) - df (((q₀ + (m : ℤ) : ℤ) : ZMod N))) := by
            ring
          (conv_lhs => rw [heq]); exact abs_add_le _ _
        have hm1 := mul_le_mul_of_nonneg_left hrd hM₂_nn
        linarith
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
      rw [Real.norm_eq_abs, hlen, abs_of_nonneg hh_pos.le] at hint_bd
      linarith [show (2 * h * M₂) * h = 2 * h ^ 2 * M₂ by ring]
    have hsum_err :
        |(∫ r in (0 : ℝ)..((K : ℝ) * h), interp1D P_box N df (a + r)) -
          (f (((q₀ + (K : ℤ) : ℤ) : ZMod N)) - f (q₀ : ZMod N))| ≤
        2 * d * h * M₂ := by
      rw [hint_K_eq, hf_tel, ← Finset.sum_sub_distrib]
      calc |∑ m ∈ Finset.range K,
              ((∫ r in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), interp1D P_box N df (a + r)) -
               h * df (((q₀ + (m : ℤ) : ℤ) : ZMod N)))|
          ≤ ∑ m ∈ Finset.range K,
              |(∫ r in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), interp1D P_box N df (a + r)) -
               h * df (((q₀ + (m : ℤ) : ℤ) : ZMod N))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.range K, (2 * h ^ 2 * M₂) := Finset.sum_le_sum hcell_err
        _ = 2 * ((K : ℝ) * h) * h * M₂ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * d * h * M₂ := by
            have hm := mul_le_mul_of_nonneg_right hKh_le (by positivity : 0 ≤ 2 * h * M₂)
            linarith
    -- 4. Remainder endpoint bounds (all ≤ h * M₁):
    have he1 : |interp1D P_box N f (a + d) - interp1D P_box N f (a + (K : ℝ) * h)| ≤ h * M₁ := by
      have hl := interp1D_lipschitz hP_box N f hM₁ (a + (K : ℝ) * h) (a + d)
      rw [show (a + d) - (a + (K : ℝ) * h) = d - (K : ℝ) * h by ring,
        abs_of_nonneg hrem_nn] at hl
      exact le_trans hl (by nlinarith)
    have he2 : |interp1D P_box N f (a + (K : ℝ) * h) - f (((q₀ + (K : ℤ) : ℤ) : ZMod N))| ≤
        h * M₁ := by
      have hfl := interp1D_sub_floor hP_box N f hM₁ (a + (K : ℝ) * h)
      dsimp only at hfl
      rwa [hfloor_step K] at hfl
    have he3 : |interp1D P_box N f a - f (q₀ : ZMod N)| ≤ h * M₁ :=
      interp1D_sub_floor hP_box N f hM₁ a
    have he4 : |∫ r in ((K : ℝ) * h)..d, interp1D P_box N df (a + r)| ≤ h * M₁ := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun r => interp1D P_box N df (a + r)) (a := (K : ℝ) * h) (b := d) (C := M₁)
        fun r _ => by rw [Real.norm_eq_abs]; exact interp1D_abs_le P_box N df hM₁ (a + r)
      rw [Real.norm_eq_abs, abs_of_nonneg hrem_nn] at hbd
      exact le_trans hbd (by nlinarith)
    rw [hint_split]
    have hdecomp :
        (interp1D P_box N f (a + d) - interp1D P_box N f a) -
          ((∫ r in (0 : ℝ)..((K : ℝ) * h), interp1D P_box N df (a + r)) +
           (∫ r in ((K : ℝ) * h)..d, interp1D P_box N df (a + r))) =
        (interp1D P_box N f (a + d) - interp1D P_box N f (a + (K : ℝ) * h)) +
        (interp1D P_box N f (a + (K : ℝ) * h) - f (((q₀ + (K : ℤ) : ℤ) : ZMod N))) -
        (interp1D P_box N f a - f (q₀ : ZMod N)) -
        ((∫ r in (0 : ℝ)..((K : ℝ) * h), interp1D P_box N df (a + r)) -
          (f (((q₀ + (K : ℤ) : ℤ) : ZMod N)) - f (q₀ : ZMod N))) -
        (∫ r in ((K : ℝ) * h)..d, interp1D P_box N df (a + r)) := by ring
    rw [hdecomp]
    have htri : ∀ x1 x2 x3 x4 x5 : ℝ,
        |x1 + x2 - x3 - x4 - x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := by
      intro x1 x2 x3 x4 x5
      have h1 : x1 + x2 - x3 - x4 - x5 = (((x1 + x2) + (-x3)) + (-x4)) + (-x5) := by ring
      rw [h1]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_neg x5]
      refine add_le_add (le_trans (abs_add_le _ _) ?_) le_rfl
      rw [abs_neg x4]
      refine add_le_add (le_trans (abs_add_le _ _) ?_) le_rfl
      rw [abs_neg x3]
      exact add_le_add (abs_add_le _ _) le_rfl
    refine le_trans (htri _ _ _ _ _) ?_
    linarith [he1, he2, he3, he4, hsum_err]
  by_cases hτ : 0 ≤ τ
  · rw [abs_of_nonneg hτ]
    exact hnonneg_case t₀ τ hτ
  · have hneg_nn : 0 ≤ -τ := by linarith
    rw [abs_of_neg (lt_of_not_ge hτ)]
    have hshift : ∫ r in (0 : ℝ)..τ, interp1D P_box N df (t₀ + r) =
        - ∫ u in (0 : ℝ)..(-τ), interp1D P_box N df ((t₀ + τ) + u) := by
      have hcomp : ∫ u in (0 : ℝ)..(-τ), interp1D P_box N df ((t₀ + τ) + u) =
          ∫ x in ((t₀ + τ) + 0)..((t₀ + τ) + (-τ)), interp1D P_box N df x :=
        intervalIntegral.integral_comp_add_left (fun x => interp1D P_box N df x) (t₀ + τ)
      have hcomp0 : ∫ r in (0 : ℝ)..τ, interp1D P_box N df (t₀ + r) =
          ∫ x in (t₀ + 0)..(t₀ + τ), interp1D P_box N df x :=
        intervalIntegral.integral_comp_add_left (fun x => interp1D P_box N df x) t₀
      rw [hcomp0, hcomp, show (t₀ + τ) + 0 = t₀ + τ by ring,
        show (t₀ + τ) + (-τ) = t₀ by ring, show t₀ + 0 = t₀ by ring,
        intervalIntegral.integral_symm (t₀ + τ) t₀]
    rw [hshift]
    have hrev :
        |(interp1D P_box N f (t₀ + τ) - interp1D P_box N f t₀) -
          (- ∫ u in (0 : ℝ)..(-τ), interp1D P_box N df ((t₀ + τ) + u))| =
        |(interp1D P_box N f ((t₀ + τ) + (-τ)) - interp1D P_box N f (t₀ + τ)) -
          ∫ u in (0 : ℝ)..(-τ), interp1D P_box N df ((t₀ + τ) + u)| := by
      rw [show (t₀ + τ) + (-τ) = t₀ by ring, ← abs_neg]
      congr 1; ring
    rw [hrev]
    exact hnonneg_case (t₀ + τ) (-τ) hneg_nn

/-- Explicit 3-tuple constructor for `Grid3 N = Fin 3 → ZMod N`. -/
def mkGrid3 {N : ℕ} (j₀ j₁ j₂ : ZMod N) : Grid3 N
  | 0 => j₀
  | 1 => j₁
  | 2 => j₂

private lemma mkGrid3_eta {N : ℕ} (m : Grid3 N) :
    mkGrid3 (m 0) (m 1) (m 2) = m := by
  ext i; fin_cases i <;> rfl

/-- Cell-corner grid index `floorGrid3 P_box N x : Grid3 N` associated to `x : Vec3`. -/
def floorGrid3 (P_box : ℝ) (N : ℕ) (x : Vec3) : Grid3 N :=
  let h : ℝ := 2 * P_box / (N : ℝ)
  fun i => ((Int.floor ((x i + P_box) / h) : ℤ) : ZMod N)

/-- 3D `(2 * P_box)`-periodic trilinear interpolation of `u : Grid3 N → ℝ` onto `Vec3`. -/
def trilinearInterp3 (P_box : ℝ) (N : ℕ) (u : Grid3 N → ℝ) (x : Vec3) : ℝ :=
  interp1D P_box N (fun j₀ =>
    interp1D P_box N (fun j₁ =>
      interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) (x 2))
    (x 1))
  (x 0)

private lemma trilinearInterp3_linear (P_box : ℝ) (N : ℕ) (a b : ℝ)
    (u v : Grid3 N → ℝ) (x : Vec3) :
    trilinearInterp3 P_box N (fun m => a * u m + b * v m) x =
      a * trilinearInterp3 P_box N u x + b * trilinearInterp3 P_box N v x := by
  dsimp only [trilinearInterp3]
  have h2 : ∀ j₀ j₁ : ZMod N,
      interp1D P_box N (fun j₂ => a * u (mkGrid3 j₀ j₁ j₂) + b * v (mkGrid3 j₀ j₁ j₂)) (x 2) =
        a * interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) (x 2) +
        b * interp1D P_box N (fun j₂ => v (mkGrid3 j₀ j₁ j₂)) (x 2) :=
    fun j₀ j₁ => interp1D_linear P_box N a b _ _ (x 2)
  simp_rw [h2]
  have h1 : ∀ j₀ : ZMod N,
      interp1D P_box N (fun j₁ =>
        a * interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) (x 2) +
        b * interp1D P_box N (fun j₂ => v (mkGrid3 j₀ j₁ j₂)) (x 2)) (x 1) =
      a * interp1D P_box N (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) (x 2)) (x 1) +
      b * interp1D P_box N (fun j₁ => interp1D P_box N (fun j₂ => v (mkGrid3 j₀ j₁ j₂)) (x 2)) (x 1) :=
    fun j₀ => interp1D_linear P_box N a b _ _ (x 1)
  simp_rw [h1]
  exact interp1D_linear P_box N a b _ _ (x 0)

private lemma trilinearInterp3_abs_le (P_box : ℝ) (N : ℕ) [NeZero N]
    (u : Grid3 N → ℝ) (x : Vec3) :
    |trilinearInterp3 P_box N u x| ≤ gridSupNorm u :=
  interp1D_abs_le P_box N _ (fun j₀ =>
    interp1D_abs_le P_box N _ (fun j₁ =>
      interp1D_abs_le P_box N _ (fun j₂ => abs_le_gridSupNorm u (mkGrid3 j₀ j₁ j₂)) (x 2))
    (x 1))
  (x 0)

private lemma basisVec3_apply (a k : Fin 3) :
    (basisVec3 a) k = if k = a then 1 else 0 := by
  fin_cases a <;> fin_cases k <;> simp [basisVec3]

private lemma trilinearInterp3_periodic {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (u : Grid3 N → ℝ) (x : Vec3) (i : Fin 3) :
    trilinearInterp3 P_box N u (x + (2 * P_box) • basisVec3 i) =
      trilinearInterp3 P_box N u x := by
  have hcoord : ∀ a k : Fin 3,
      (x + (2 * P_box) • basisVec3 a) k = if k = a then x a + 2 * P_box else x k := by
    intro a k
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec3_apply]
    split_ifs with hka
    · subst hka; ring
    · ring
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi_cases with rfl | rfl | rfl <;> dsimp only [trilinearInterp3]
  · rw [hcoord 0 0, hcoord 0 1, hcoord 0 2]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
    exact interp1D_periodic hP_box N _ (x 0)
  · rw [hcoord 1 0, hcoord 1 1, hcoord 1 2]
    simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]
    congr 1; funext j₀
    exact interp1D_periodic hP_box N _ (x 1)
  · rw [hcoord 2 0, hcoord 2 1, hcoord 2 2]
    simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
    congr 1; funext j₀; congr 1; funext j₁
    exact interp1D_periodic hP_box N _ (x 2)

private lemma trilinearInterp3_gridPoint3 {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (u : Grid3 N → ℝ) (m : Grid3 N) :
    trilinearInterp3 P_box N u (gridPoint3 P_box N m) = u m := by
  dsimp only [trilinearInterp3]
  have hc : ∀ i : Fin 3,
      gridPoint3 P_box N m i = -P_box + (2 * P_box / (N : ℝ)) * ((m i).val : ℝ) := by
    intro i; dsimp only [gridPoint3]; simp; ring
  rw [hc 0, hc 1, hc 2]
  have h2 : ∀ j₀ j₁ : ZMod N,
      interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂))
        (-P_box + (2 * P_box / (N : ℝ)) * ((m 2).val : ℝ)) = u (mkGrid3 j₀ j₁ (m 2)) :=
    fun j₀ j₁ => interp1D_at_node hP_box N _ (m 2)
  simp_rw [h2]
  have h1 : ∀ j₀ : ZMod N,
      interp1D P_box N (fun j₁ => u (mkGrid3 j₀ j₁ (m 2)))
        (-P_box + (2 * P_box / (N : ℝ)) * ((m 1).val : ℝ)) = u (mkGrid3 j₀ (m 1) (m 2)) :=
    fun j₀ => interp1D_at_node hP_box N _ (m 1)
  simp_rw [h1]
  rw [interp1D_at_node hP_box N _ (m 0), mkGrid3_eta]

private lemma mkGrid3_shift0 {N : ℕ} (j₀ j₁ j₂ : ZMod N) :
    mkGrid3 (j₀ + 1) j₁ j₂ = mkGrid3 j₀ j₁ j₂ + gridBasis3 N 0 := by
  ext i; fin_cases i <;> simp [mkGrid3, gridBasis3]

private lemma mkGrid3_shift1 {N : ℕ} (j₀ j₁ j₂ : ZMod N) :
    mkGrid3 j₀ (j₁ + 1) j₂ = mkGrid3 j₀ j₁ j₂ + gridBasis3 N 1 := by
  ext i; fin_cases i <;> simp [mkGrid3, gridBasis3]

private lemma mkGrid3_shift2 {N : ℕ} (j₀ j₁ j₂ : ZMod N) :
    mkGrid3 j₀ j₁ (j₂ + 1) = mkGrid3 j₀ j₁ j₂ + gridBasis3 N 2 := by
  ext i; fin_cases i <;> simp [mkGrid3, gridBasis3]

private lemma fwdDiff1D_nested0 (P_box : ℝ) (N : ℕ) (u : Grid3 N → ℝ) (y₁ y₂ : ℝ) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    fwdDiff1D h (fun j₀ =>
      interp1D P_box N (fun j₁ =>
        interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) y₂) y₁) =
    fun j₀ =>
      interp1D P_box N (fun j₁ =>
        interp1D P_box N (fun j₂ => gridFwdDiff h 0 u (mkGrid3 j₀ j₁ j₂)) y₂) y₁ := by
  intro h; funext j₀
  dsimp only [fwdDiff1D]
  have h1 := interp1D_linear P_box N (1 / h) (- (1 / h))
    (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 (j₀ + 1) j₁ j₂)) y₂)
    (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) y₂) y₁
  have h2 : ∀ j₁ : ZMod N,
      (1 / h) * interp1D P_box N (fun j₂ => u (mkGrid3 (j₀ + 1) j₁ j₂)) y₂ +
      (- (1 / h)) * interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) y₂ =
      interp1D P_box N (fun j₂ => gridFwdDiff h 0 u (mkGrid3 j₀ j₁ j₂)) y₂ := by
    intro j₁
    rw [← interp1D_linear]
    congr 1; funext j₂
    dsimp only [gridFwdDiff]; rw [mkGrid3_shift0]; ring
  simp_rw [h2] at h1
  linarith [h1, show (interp1D P_box N (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 (j₀ + 1) j₁ j₂)) y₂) y₁ -
      interp1D P_box N (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) y₂) y₁) / h =
    (1 / h) * interp1D P_box N (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 (j₀ + 1) j₁ j₂)) y₂) y₁ +
    (- (1 / h)) * interp1D P_box N (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) y₂) y₁ by ring]

private lemma fwdDiff1D_nested1 (P_box : ℝ) (N : ℕ) (u : Grid3 N → ℝ) (j₀ : ZMod N) (y₂ : ℝ) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    fwdDiff1D h (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) y₂) =
    fun j₁ => interp1D P_box N (fun j₂ => gridFwdDiff h 1 u (mkGrid3 j₀ j₁ j₂)) y₂ := by
  intro h; funext j₁
  dsimp only [fwdDiff1D]
  have h1 := interp1D_linear P_box N (1 / h) (- (1 / h))
    (fun j₂ => u (mkGrid3 j₀ (j₁ + 1) j₂))
    (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) y₂
  have h2 : (fun j₂ => (1 / h) * u (mkGrid3 j₀ (j₁ + 1) j₂) + (- (1 / h)) * u (mkGrid3 j₀ j₁ j₂)) =
      fun j₂ => gridFwdDiff h 1 u (mkGrid3 j₀ j₁ j₂) := by
    funext j₂; dsimp only [gridFwdDiff]; rw [mkGrid3_shift1]; ring
  rw [h2] at h1
  linarith [h1, show (interp1D P_box N (fun j₂ => u (mkGrid3 j₀ (j₁ + 1) j₂)) y₂ -
      interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) y₂) / h =
    (1 / h) * interp1D P_box N (fun j₂ => u (mkGrid3 j₀ (j₁ + 1) j₂)) y₂ +
    (- (1 / h)) * interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) y₂ by ring]

private lemma fwdDiff1D_nested2 (P_box : ℝ) (N : ℕ) (u : Grid3 N → ℝ) (j₀ j₁ : ZMod N) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    fwdDiff1D h (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) =
    fun j₂ => gridFwdDiff h 2 u (mkGrid3 j₀ j₁ j₂) := by
  intro h; funext j₂
  dsimp only [fwdDiff1D, gridFwdDiff]
  rw [mkGrid3_shift2]

/-- Global spatial Lipschitz bound for `trilinearInterp3`:
`|trilinearInterp3 P_box N u y - trilinearInterp3 P_box N u x| ≤ (∑ i, ‖Δ_i u‖_∞) * ‖y - x‖`. -/
private lemma trilinearInterp3_lipschitz {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (u : Grid3 N → ℝ) (x y : Vec3) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    |trilinearInterp3 P_box N u y - trilinearInterp3 P_box N u x| ≤
      (∑ i : Fin 3, gridSupNorm (gridFwdDiff h i u)) * ‖y - x‖ := by
  intro h
  have hcoord_le : ∀ i : Fin 3, |y i - x i| ≤ ‖y - x‖ := by
    intro i
    have h1 := PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (y - x) i
    simpa [Real.norm_eq_abs] using h1
  let F : ℝ → ℝ → ℝ → ℝ := fun a₀ a₁ a₂ =>
    interp1D P_box N (fun j₀ =>
      interp1D P_box N (fun j₁ =>
        interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) a₂) a₁) a₀
  have hd0 : |F (y 0) (x 1) (x 2) - F (x 0) (x 1) (x 2)| ≤
      gridSupNorm (gridFwdDiff h 0 u) * ‖y - x‖ := by
    have hbd : ∀ j₀ : ZMod N,
        |fwdDiff1D h (fun j =>
          interp1D P_box N (fun j₁ =>
            interp1D P_box N (fun j₂ => u (mkGrid3 j j₁ j₂)) (x 2)) (x 1)) j₀| ≤
        gridSupNorm (gridFwdDiff h 0 u) := by
      intro j₀; rw [fwdDiff1D_nested0]
      exact interp1D_abs_le P_box N _ (fun j₁ =>
        interp1D_abs_le P_box N _ (fun j₂ =>
          abs_le_gridSupNorm (gridFwdDiff h 0 u) (mkGrid3 j₀ j₁ j₂)) (x 2)) (x 1)
    exact le_trans (interp1D_lipschitz hP_box N _ hbd (x 0) (y 0))
      (mul_le_mul_of_nonneg_left (hcoord_le 0) (gridSupNorm_nonneg _))
  have hsub_interp : ∀ (f g : ZMod N → ℝ) (t : ℝ),
      interp1D P_box N f t - interp1D P_box N g t =
      interp1D P_box N (fun j => f j - g j) t := by
    intro f g t
    have h1 := interp1D_linear P_box N 1 (-1) f g t
    have hfn : (fun j => 1 * f j + (-1) * g j) = fun j => f j - g j := by funext j; ring
    rw [hfn] at h1; linarith
  have hd1 : |F (y 0) (y 1) (x 2) - F (y 0) (x 1) (x 2)| ≤
      gridSupNorm (gridFwdDiff h 1 u) * ‖y - x‖ := by
    dsimp only [F]; rw [hsub_interp]
    refine interp1D_abs_le P_box N _ (fun j₀ => ?_) (y 0)
    have hbd : ∀ j₁ : ZMod N,
        |fwdDiff1D h (fun j =>
          interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j j₂)) (x 2)) j₁| ≤
        gridSupNorm (gridFwdDiff h 1 u) := by
      intro j₁; rw [fwdDiff1D_nested1]
      exact interp1D_abs_le P_box N _ (fun j₂ =>
        abs_le_gridSupNorm (gridFwdDiff h 1 u) (mkGrid3 j₀ j₁ j₂)) (x 2)
    exact le_trans (interp1D_lipschitz hP_box N _ hbd (x 1) (y 1))
      (mul_le_mul_of_nonneg_left (hcoord_le 1) (gridSupNorm_nonneg _))
  have hd2 : |F (y 0) (y 1) (y 2) - F (y 0) (y 1) (x 2)| ≤
      gridSupNorm (gridFwdDiff h 2 u) * ‖y - x‖ := by
    dsimp only [F]; rw [hsub_interp]
    refine interp1D_abs_le P_box N _ (fun j₀ => ?_) (y 0)
    rw [hsub_interp]
    refine interp1D_abs_le P_box N _ (fun j₁ => ?_) (y 1)
    have hbd : ∀ j₂ : ZMod N,
        |fwdDiff1D h (fun j => u (mkGrid3 j₀ j₁ j)) j₂| ≤
        gridSupNorm (gridFwdDiff h 2 u) := by
      intro j₂; rw [fwdDiff1D_nested2]
      exact abs_le_gridSupNorm (gridFwdDiff h 2 u) (mkGrid3 j₀ j₁ j₂)
    exact le_trans (interp1D_lipschitz hP_box N _ hbd (x 2) (y 2))
      (mul_le_mul_of_nonneg_left (hcoord_le 2) (gridSupNorm_nonneg _))
  have htel : trilinearInterp3 P_box N u y - trilinearInterp3 P_box N u x =
      (F (y 0) (y 1) (y 2) - F (y 0) (y 1) (x 2)) +
      (F (y 0) (y 1) (x 2) - F (y 0) (x 1) (x 2)) +
      (F (y 0) (x 1) (x 2) - F (x 0) (x 1) (x 2)) := by
    dsimp only [trilinearInterp3, F]; ring
  rw [htel, Fin.sum_univ_three]
  have htri : ∀ x1 x2 x3 : ℝ, |x1 + x2 + x3| ≤ |x1| + |x2| + |x3| :=
    fun x1 x2 x3 => le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  have ht := htri (F (y 0) (y 1) (y 2) - F (y 0) (y 1) (x 2))
    (F (y 0) (y 1) (x 2) - F (y 0) (x 1) (x 2))
    (F (y 0) (x 1) (x 2) - F (x 0) (x 1) (x 2))
  linarith [ht, hd0, hd1, hd2,
    show (gridSupNorm (gridFwdDiff h 0 u) + gridSupNorm (gridFwdDiff h 1 u) +
          gridSupNorm (gridFwdDiff h 2 u)) * ‖y - x‖ =
      gridSupNorm (gridFwdDiff h 0 u) * ‖y - x‖ +
      gridSupNorm (gridFwdDiff h 1 u) * ‖y - x‖ +
      gridSupNorm (gridFwdDiff h 2 u) * ‖y - x‖ by ring]

/-- Cell-corner proximity bound for `trilinearInterp3` at every `x : Vec3`:
`|trilinearInterp3 P_box N u x - u (floorGrid3 P_box N x)| ≤ h * ∑_i ‖Δ_i u‖_∞`. -/
private lemma trilinearInterp3_sub_floorGrid3 {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (u : Grid3 N → ℝ) (x : Vec3) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    |trilinearInterp3 P_box N u x - u (floorGrid3 P_box N x)| ≤
      h * ∑ i : Fin 3, gridSupNorm (gridFwdDiff h i u) := by
  intro h
  let m := floorGrid3 P_box N x
  have hm_eq : mkGrid3 (m 0) (m 1) (m 2) = m := mkGrid3_eta m
  have hb0 :
      |trilinearInterp3 P_box N u x -
        interp1D P_box N (fun j₁ =>
          interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) j₁ j₂)) (x 2)) (x 1)| ≤
      h * gridSupNorm (gridFwdDiff h 0 u) := by
    have hbd : ∀ j₀ : ZMod N,
        |fwdDiff1D h (fun j =>
          interp1D P_box N (fun j₁ =>
            interp1D P_box N (fun j₂ => u (mkGrid3 j j₁ j₂)) (x 2)) (x 1)) j₀| ≤
        gridSupNorm (gridFwdDiff h 0 u) := by
      intro j₀; rw [fwdDiff1D_nested0]
      exact interp1D_abs_le P_box N _ (fun j₁ =>
        interp1D_abs_le P_box N _ (fun j₂ =>
          abs_le_gridSupNorm (gridFwdDiff h 0 u) (mkGrid3 j₀ j₁ j₂)) (x 2)) (x 1)
    exact interp1D_sub_floor hP_box N _ hbd (x 0)
  have hb1 :
      |interp1D P_box N (fun j₁ =>
          interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) j₁ j₂)) (x 2)) (x 1) -
        interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) (m 1) j₂)) (x 2)| ≤
      h * gridSupNorm (gridFwdDiff h 1 u) := by
    have hbd : ∀ j₁ : ZMod N,
        |fwdDiff1D h (fun j =>
          interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) j j₂)) (x 2)) j₁| ≤
        gridSupNorm (gridFwdDiff h 1 u) := by
      intro j₁; rw [fwdDiff1D_nested1]
      exact interp1D_abs_le P_box N _ (fun j₂ =>
        abs_le_gridSupNorm (gridFwdDiff h 1 u) (mkGrid3 (m 0) j₁ j₂)) (x 2)
    exact interp1D_sub_floor hP_box N _ hbd (x 1)
  have hb2 :
      |interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) (m 1) j₂)) (x 2) - u m| ≤
      h * gridSupNorm (gridFwdDiff h 2 u) := by
    rw [← hm_eq]
    have hbd : ∀ j₂ : ZMod N,
        |fwdDiff1D h (fun j => u (mkGrid3 (m 0) (m 1) j)) j₂| ≤
        gridSupNorm (gridFwdDiff h 2 u) := by
      intro j₂; rw [fwdDiff1D_nested2]
      exact abs_le_gridSupNorm (gridFwdDiff h 2 u) (mkGrid3 (m 0) (m 1) j₂)
    exact interp1D_sub_floor hP_box N _ hbd (x 2)
  have htel : trilinearInterp3 P_box N u x - u m =
      (trilinearInterp3 P_box N u x -
        interp1D P_box N (fun j₁ =>
          interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) j₁ j₂)) (x 2)) (x 1)) +
      (interp1D P_box N (fun j₁ =>
          interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) j₁ j₂)) (x 2)) (x 1) -
        interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) (m 1) j₂)) (x 2)) +
      (interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) (m 1) j₂)) (x 2) - u m) := by ring
  rw [htel, Fin.sum_univ_three]
  have htri : ∀ x1 x2 x3 : ℝ, |x1 + x2 + x3| ≤ |x1| + |x2| + |x3| :=
    fun x1 x2 x3 => le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  have ht := htri
    (trilinearInterp3 P_box N u x -
      interp1D P_box N (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) j₁ j₂)) (x 2)) (x 1))
    (interp1D P_box N (fun j₁ => interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) j₁ j₂)) (x 2)) (x 1) -
      interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) (m 1) j₂)) (x 2))
    (interp1D P_box N (fun j₂ => u (mkGrid3 (m 0) (m 1) j₂)) (x 2) - u m)
  linarith [ht, hb0, hb1, hb2]

private lemma hasDerivAt_trilinearInterp3_time (P_box : ℝ) (N : ℕ)
    {U : ℝ → Grid3 N → ℝ} {U' : Grid3 N → ℝ} {s : ℝ}
    (hd : ∀ m : Grid3 N, HasDerivAt (fun τ => U τ m) (U' m) s) (x : Vec3) :
    HasDerivAt (fun τ => trilinearInterp3 P_box N (U τ) x)
      (trilinearInterp3 P_box N U' x) s :=
  hasDerivAt_interp1D_time P_box N (fun j₀ =>
    hasDerivAt_interp1D_time P_box N (fun j₁ =>
      hasDerivAt_interp1D_time P_box N (fun j₂ => hd (mkGrid3 j₀ j₁ j₂)) (x 2))
    (x 1))
  (x 0)

/-- Coordinate-line FTC defect bound for `trilinearInterp3` in any spatial direction `i : Fin 3`. -/
private lemma trilinearInterp3_line_integral_approx {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] (u : Grid3 N → ℝ) (i : Fin 3) (x : Vec3) (τ : ℝ) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    |(trilinearInterp3 P_box N u (x + τ • basisVec3 i) - trilinearInterp3 P_box N u x) -
      ∫ r in (0 : ℝ)..τ, trilinearInterp3 P_box N (gridFwdDiff h i u) (x + r • basisVec3 i)| ≤
    h * (4 * gridSupNorm (gridFwdDiff h i u) +
         2 * |τ| * gridSupNorm (gridFwdDiff h i (gridFwdDiff h i u))) := by
  intro h
  have hcoord : ∀ (a k : Fin 3) (r : ℝ),
      (x + r • basisVec3 a) k = if k = a then x a + r else x k := by
    intro a k r
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec3_apply]
    split_ifs with hka
    · subst hka; ring
    · ring
  have hconv_int : ∀ (f g : ℝ → ℝ) (θ : ℝ),
      Continuous f → Continuous g →
      ∫ r in (0 : ℝ)..τ, ((1 - θ) * f r + θ * g r) =
        (1 - θ) * (∫ r in (0 : ℝ)..τ, f r) + θ * (∫ r in (0 : ℝ)..τ, g r) := by
    intro f g θ hf hg
    rw [intervalIntegral.integral_add
      ((hf.const_mul _).intervalIntegrable _ _) ((hg.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hconv_abs : ∀ (A B C : ℝ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      |A| ≤ C → |B| ≤ C → |(1 - θ) * A + θ * B| ≤ C := by
    intro A B C θ hθ0 hθ1 hA hB
    have h1θ : 0 ≤ 1 - θ := by linarith
    calc |(1 - θ) * A + θ * B|
        ≤ |(1 - θ) * A| + |θ * B| := abs_add_le _ _
      _ = (1 - θ) * |A| + θ * |B| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * C + θ * C :=
          add_le_add (mul_le_mul_of_nonneg_left hA h1θ) (mul_le_mul_of_nonneg_left hB hθ0)
      _ = C := by ring
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi_cases with rfl | rfl | rfl
  · -- Direction 0
    have hpt : ∀ (v : Grid3 N → ℝ) (r : ℝ),
        trilinearInterp3 P_box N v (x + r • basisVec3 0) =
        interp1D P_box N (fun j₀ =>
          interp1D P_box N (fun j₁ =>
            interp1D P_box N (fun j₂ => v (mkGrid3 j₀ j₁ j₂)) (x 2)) (x 1)) (x 0 + r) := by
      intro v r; dsimp only [trilinearInterp3]
      simp [hcoord 0]
    have h0 : trilinearInterp3 P_box N u x =
        interp1D P_box N (fun j₀ =>
          interp1D P_box N (fun j₁ =>
            interp1D P_box N (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) (x 2)) (x 1)) (x 0) := rfl
    rw [hpt u τ, h0]
    simp_rw [hpt (gridFwdDiff h 0 u)]
    rw [← fwdDiff1D_nested0 P_box N u (x 1) (x 2)]
    refine interp1D_line_integral_approx hP_box N _ ?_ ?_ (x 0) τ
    · intro j₀; rw [fwdDiff1D_nested0]
      exact interp1D_abs_le P_box N _ (fun j₁ =>
        interp1D_abs_le P_box N _ (fun j₂ =>
          abs_le_gridSupNorm (gridFwdDiff h 0 u) (mkGrid3 j₀ j₁ j₂)) (x 2)) (x 1)
    · intro j₀; rw [fwdDiff1D_nested0, fwdDiff1D_nested0]
      exact interp1D_abs_le P_box N _ (fun j₁ =>
        interp1D_abs_le P_box N _ (fun j₂ =>
          abs_le_gridSupNorm (gridFwdDiff h 0 (gridFwdDiff h 0 u))
            (mkGrid3 j₀ j₁ j₂)) (x 2)) (x 1)
  · -- Direction 1
    let g_fn : (Grid3 N → ℝ) → ZMod N → ℝ → ℝ := fun v j₀ y₁ =>
      interp1D P_box N (fun j₁ =>
        interp1D P_box N (fun j₂ => v (mkGrid3 j₀ j₁ j₂)) (x 2)) y₁
    have hg_cont : ∀ (v : Grid3 N → ℝ) (j₀ : ZMod N),
        Continuous (fun r => g_fn v j₀ (x 1 + r)) :=
      fun v j₀ => (continuous_interp1D hP_box N _).comp (continuous_const.add continuous_id)
    have hpt : ∀ (v : Grid3 N → ℝ) (r : ℝ),
        trilinearInterp3 P_box N v (x + r • basisVec3 1) =
        interp1D P_box N (fun j₀ => g_fn v j₀ (x 1 + r)) (x 0) := by
      intro v r; dsimp only [trilinearInterp3, g_fn]
      simp [hcoord 1]
    have h0 : trilinearInterp3 P_box N u x =
        interp1D P_box N (fun j₀ => g_fn u j₀ (x 1)) (x 0) := rfl
    rw [hpt u τ, h0]
    simp_rw [hpt (gridFwdDiff h 1 u)]
    dsimp only [interp1D]
    set u₀ : ℝ := (x 0 + P_box) / h
    set q₀ : ℤ := Int.floor u₀
    set θ₀ : ℝ := u₀ - (q₀ : ℝ)
    have hθ0 : 0 ≤ θ₀ := sub_nonneg.mpr (Int.floor_le u₀)
    have hθ1 : θ₀ ≤ 1 := by linarith [(Int.lt_floor_add_one u₀).le]
    rw [hconv_int _ _ θ₀ (hg_cont _ _) (hg_cont _ _)]
    have halg :
        (((1 - θ₀) * g_fn u (q₀ : ZMod N) (x 1 + τ) +
          θ₀ * g_fn u (((q₀ + 1 : ℤ) : ZMod N)) (x 1 + τ)) -
         ((1 - θ₀) * g_fn u (q₀ : ZMod N) (x 1) +
          θ₀ * g_fn u (((q₀ + 1 : ℤ) : ZMod N)) (x 1))) -
        ((1 - θ₀) * (∫ r in (0 : ℝ)..τ, g_fn (gridFwdDiff h 1 u) (q₀ : ZMod N) (x 1 + r)) +
         θ₀ * (∫ r in (0 : ℝ)..τ, g_fn (gridFwdDiff h 1 u) (((q₀ + 1 : ℤ) : ZMod N)) (x 1 + r))) =
        (1 - θ₀) * ((g_fn u (q₀ : ZMod N) (x 1 + τ) - g_fn u (q₀ : ZMod N) (x 1)) -
          ∫ r in (0 : ℝ)..τ, g_fn (gridFwdDiff h 1 u) (q₀ : ZMod N) (x 1 + r)) +
        θ₀ * ((g_fn u (((q₀ + 1 : ℤ) : ZMod N)) (x 1 + τ) -
            g_fn u (((q₀ + 1 : ℤ) : ZMod N)) (x 1)) -
          ∫ r in (0 : ℝ)..τ, g_fn (gridFwdDiff h 1 u) (((q₀ + 1 : ℤ) : ZMod N)) (x 1 + r)) := by
      ring
    rw [halg]
    have hj_bd : ∀ j₀ : ZMod N,
        |(g_fn u j₀ (x 1 + τ) - g_fn u j₀ (x 1)) -
          ∫ r in (0 : ℝ)..τ, g_fn (gridFwdDiff h 1 u) j₀ (x 1 + r)| ≤
        h * (4 * gridSupNorm (gridFwdDiff h 1 u) +
             2 * |τ| * gridSupNorm (gridFwdDiff h 1 (gridFwdDiff h 1 u))) := by
      intro j₀; dsimp only [g_fn]
      have hfn1 := (fwdDiff1D_nested1 P_box N u j₀ (x 2)).symm
      rw [hfn1]
      refine interp1D_line_integral_approx hP_box N _ ?_ ?_ (x 1) τ
      · intro j₁; rw [fwdDiff1D_nested1]
        exact interp1D_abs_le P_box N _ (fun j₂ =>
          abs_le_gridSupNorm (gridFwdDiff h 1 u) (mkGrid3 j₀ j₁ j₂)) (x 2)
      · intro j₁; rw [fwdDiff1D_nested1, fwdDiff1D_nested1]
        exact interp1D_abs_le P_box N _ (fun j₂ =>
          abs_le_gridSupNorm (gridFwdDiff h 1 (gridFwdDiff h 1 u))
            (mkGrid3 j₀ j₁ j₂)) (x 2)
    exact hconv_abs _ _ _ θ₀ hθ0 hθ1 (hj_bd _) (hj_bd _)
  · -- Direction 2
    let g₂ : (Grid3 N → ℝ) → ZMod N → ZMod N → ℝ → ℝ := fun v j₀ j₁ y₂ =>
      interp1D P_box N (fun j₂ => v (mkGrid3 j₀ j₁ j₂)) y₂
    have hg₂_cont : ∀ (v : Grid3 N → ℝ) (j₀ j₁ : ZMod N),
        Continuous (fun r => g₂ v j₀ j₁ (x 2 + r)) :=
      fun v j₀ j₁ => (continuous_interp1D hP_box N _).comp (continuous_const.add continuous_id)
    let g₁ : (Grid3 N → ℝ) → ZMod N → ℝ → ℝ := fun v j₀ y₂ =>
      interp1D P_box N (fun j₁ => g₂ v j₀ j₁ y₂) (x 1)
    have hg₁_cont : ∀ (v : Grid3 N → ℝ) (j₀ : ZMod N),
        Continuous (fun r => g₁ v j₀ (x 2 + r)) := by
      intro v j₀; dsimp only [g₁, interp1D]
      exact ((hg₂_cont v j₀ _).const_mul _).add ((hg₂_cont v j₀ _).const_mul _)
    have hj₁_bd : ∀ j₀ j₁ : ZMod N,
        |(g₂ u j₀ j₁ (x 2 + τ) - g₂ u j₀ j₁ (x 2)) -
          ∫ r in (0 : ℝ)..τ, g₂ (gridFwdDiff h 2 u) j₀ j₁ (x 2 + r)| ≤
        h * (4 * gridSupNorm (gridFwdDiff h 2 u) +
             2 * |τ| * gridSupNorm (gridFwdDiff h 2 (gridFwdDiff h 2 u))) := by
      intro j₀ j₁; dsimp only [g₂]
      have hfn2 : (fun j₂ => gridFwdDiff h 2 u (mkGrid3 j₀ j₁ j₂)) =
          fwdDiff1D h (fun j₂ => u (mkGrid3 j₀ j₁ j₂)) := (fwdDiff1D_nested2 P_box N u j₀ j₁).symm
      rw [hfn2]
      refine interp1D_line_integral_approx hP_box N _ ?_ ?_ (x 2) τ
      · intro j₂; rw [fwdDiff1D_nested2]
        exact abs_le_gridSupNorm (gridFwdDiff h 2 u) (mkGrid3 j₀ j₁ j₂)
      · intro j₂; rw [fwdDiff1D_nested2, fwdDiff1D_nested2]
        exact abs_le_gridSupNorm (gridFwdDiff h 2 (gridFwdDiff h 2 u)) (mkGrid3 j₀ j₁ j₂)
    have hj₀_bd : ∀ j₀ : ZMod N,
        |(g₁ u j₀ (x 2 + τ) - g₁ u j₀ (x 2)) -
          ∫ r in (0 : ℝ)..τ, g₁ (gridFwdDiff h 2 u) j₀ (x 2 + r)| ≤
        h * (4 * gridSupNorm (gridFwdDiff h 2 u) +
             2 * |τ| * gridSupNorm (gridFwdDiff h 2 (gridFwdDiff h 2 u))) := by
      intro j₀; dsimp only [g₁, interp1D]
      set u₁ : ℝ := (x 1 + P_box) / h
      set q₁ : ℤ := Int.floor u₁
      set θ₁ : ℝ := u₁ - (q₁ : ℝ)
      have hθ0 : 0 ≤ θ₁ := sub_nonneg.mpr (Int.floor_le u₁)
      have hθ1 : θ₁ ≤ 1 := by linarith [(Int.lt_floor_add_one u₁).le]
      rw [hconv_int _ _ θ₁ (hg₂_cont _ j₀ _) (hg₂_cont _ j₀ _)]
      have halg :
          (((1 - θ₁) * g₂ u j₀ (q₁ : ZMod N) (x 2 + τ) +
            θ₁ * g₂ u j₀ (((q₁ + 1 : ℤ) : ZMod N)) (x 2 + τ)) -
           ((1 - θ₁) * g₂ u j₀ (q₁ : ZMod N) (x 2) +
            θ₁ * g₂ u j₀ (((q₁ + 1 : ℤ) : ZMod N)) (x 2))) -
          ((1 - θ₁) * (∫ r in (0 : ℝ)..τ, g₂ (gridFwdDiff h 2 u) j₀ (q₁ : ZMod N) (x 2 + r)) +
           θ₁ * (∫ r in (0 : ℝ)..τ, g₂ (gridFwdDiff h 2 u) j₀ (((q₁ + 1 : ℤ) : ZMod N)) (x 2 + r))) =
          (1 - θ₁) * ((g₂ u j₀ (q₁ : ZMod N) (x 2 + τ) - g₂ u j₀ (q₁ : ZMod N) (x 2)) -
            ∫ r in (0 : ℝ)..τ, g₂ (gridFwdDiff h 2 u) j₀ (q₁ : ZMod N) (x 2 + r)) +
          θ₁ * ((g₂ u j₀ (((q₁ + 1 : ℤ) : ZMod N)) (x 2 + τ) -
              g₂ u j₀ (((q₁ + 1 : ℤ) : ZMod N)) (x 2)) -
            ∫ r in (0 : ℝ)..τ, g₂ (gridFwdDiff h 2 u) j₀ (((q₁ + 1 : ℤ) : ZMod N)) (x 2 + r)) := by
        ring
      rw [halg]
      exact hconv_abs _ _ _ θ₁ hθ0 hθ1 (hj₁_bd j₀ _) (hj₁_bd j₀ _)
    have hpt : ∀ (v : Grid3 N → ℝ) (r : ℝ),
        trilinearInterp3 P_box N v (x + r • basisVec3 2) =
        interp1D P_box N (fun j₀ => g₁ v j₀ (x 2 + r)) (x 0) := by
      intro v r; dsimp only [trilinearInterp3, g₁, g₂]
      simp [hcoord 2]
    have h0 : trilinearInterp3 P_box N u x =
        interp1D P_box N (fun j₀ => g₁ u j₀ (x 2)) (x 0) := rfl
    rw [hpt u τ, h0]
    simp_rw [hpt (gridFwdDiff h 2 u)]
    dsimp only [interp1D]
    set u₀ : ℝ := (x 0 + P_box) / h
    set q₀ : ℤ := Int.floor u₀
    set θ₀ : ℝ := u₀ - (q₀ : ℝ)
    have hθ0 : 0 ≤ θ₀ := sub_nonneg.mpr (Int.floor_le u₀)
    have hθ1 : θ₀ ≤ 1 := by linarith [(Int.lt_floor_add_one u₀).le]
    rw [hconv_int _ _ θ₀ (hg₁_cont _ _) (hg₁_cont _ _)]
    have halg :
        (((1 - θ₀) * g₁ u (q₀ : ZMod N) (x 2 + τ) +
          θ₀ * g₁ u (((q₀ + 1 : ℤ) : ZMod N)) (x 2 + τ)) -
         ((1 - θ₀) * g₁ u (q₀ : ZMod N) (x 2) +
          θ₀ * g₁ u (((q₀ + 1 : ℤ) : ZMod N)) (x 2))) -
        ((1 - θ₀) * (∫ r in (0 : ℝ)..τ, g₁ (gridFwdDiff h 2 u) (q₀ : ZMod N) (x 2 + r)) +
         θ₀ * (∫ r in (0 : ℝ)..τ, g₁ (gridFwdDiff h 2 u) (((q₀ + 1 : ℤ) : ZMod N)) (x 2 + r))) =
        (1 - θ₀) * ((g₁ u (q₀ : ZMod N) (x 2 + τ) - g₁ u (q₀ : ZMod N) (x 2)) -
          ∫ r in (0 : ℝ)..τ, g₁ (gridFwdDiff h 2 u) (q₀ : ZMod N) (x 2 + r)) +
        θ₀ * ((g₁ u (((q₀ + 1 : ℤ) : ZMod N)) (x 2 + τ) -
            g₁ u (((q₀ + 1 : ℤ) : ZMod N)) (x 2)) -
          ∫ r in (0 : ℝ)..τ, g₁ (gridFwdDiff h 2 u) (((q₀ + 1 : ℤ) : ZMod N)) (x 2 + r)) := by
      ring
    rw [halg]
    exact hconv_abs _ _ _ θ₀ hθ0 hθ1 (hj₀_bd _) (hj₀_bd _)

/-! ### Section 5C.2. Periodic Representatives, Countable Diagonal Arzelà–Ascoli, and Smoothness Upgrade -/

/-- Periodic fundamental-box representative `periodicRep3 P_box x ∈ [-P_box, P_box)^3 ⊆ B(0, 3 P_box)`. -/
def periodicRep3 (P_box : ℝ) (x : Vec3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i =>
    x i - (2 * P_box) * (Int.floor ((x i + P_box) / (2 * P_box)) : ℝ)

private lemma periodicRep3_mem_closedBall {P_box : ℝ} (hP_box : 0 < P_box) (x : Vec3) :
    periodicRep3 P_box x ∈ Metric.closedBall (0 : Vec3) (3 * P_box) := by
  have h2P : 0 < 2 * P_box := by positivity
  have hcoord : ∀ i : Fin 3, |periodicRep3 P_box x i| ≤ P_box := by
    intro i
    dsimp only [periodicRep3]
    simp only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv]
    set u : ℝ := (x i + P_box) / (2 * P_box)
    set q : ℤ := Int.floor u
    have hlo : (q : ℝ) * (2 * P_box) ≤ x i + P_box := by
      have hm := mul_le_mul_of_nonneg_right (Int.floor_le u) h2P.le
      have hr : u * (2 * P_box) = x i + P_box := by dsimp only [u]; field_simp [h2P.ne']
      rwa [hr] at hm
    have hhi : x i + P_box < ((q : ℝ) + 1) * (2 * P_box) := by
      have hm := mul_lt_mul_of_pos_right (Int.lt_floor_add_one u) h2P
      have hr : u * (2 * P_box) = x i + P_box := by dsimp only [u]; field_simp [h2P.ne']
      rwa [hr] at hm
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖periodicRep3 P_box x i‖ ^ 2 ≤ (3 * P_box) ^ 2 := by
    have hi : ∀ i : Fin 3, ‖periodicRep3 P_box x i‖ ^ 2 ≤ P_box ^ 2 := by
      intro i; rw [Real.norm_eq_abs]
      nlinarith [hcoord i, abs_nonneg (periodicRep3 P_box x i), hP_box]
    calc ∑ i : Fin 3, ‖periodicRep3 P_box x i‖ ^ 2
        ≤ ∑ _i : Fin 3, P_box ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = 3 * P_box ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * P_box) ^ 2 := by nlinarith [sq_nonneg P_box]
  exact le_trans (Real.sqrt_le_sqrt hsum) (Real.sqrt_sq (by positivity)).le

private lemma periodic_shift_int_vec3 {P_box : ℝ} {F : Vec3 → ℝ}
    (hper : ∀ (y : Vec3) (i : Fin 3), F (y + (2 * P_box) • basisVec3 i) = F y)
    (y : Vec3) (i : Fin 3) (k : ℤ) :
    F (y + ((2 * P_box) * (k : ℝ)) • basisVec3 i) = F y := by
  have hnat : ∀ (w : Vec3) (n : ℕ),
      F (w + ((2 * P_box) * (n : ℝ)) • basisVec3 i) = F w := by
    intro w n
    induction n with
    | zero => simp
    | succ n ih =>
        have heq : w + ((2 * P_box) * ((n + 1 : ℕ) : ℝ)) • basisVec3 i =
            (w + ((2 * P_box) * (n : ℝ)) • basisVec3 i) + (2 * P_box) • basisVec3 i := by
          ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
        rw [heq, hper, ih]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact_mod_cast hnat y n
  · symm
    have heq : (y + ((2 * P_box) * ((- (n : ℤ) : ℤ) : ℝ)) • basisVec3 i) +
        ((2 * P_box) * (n : ℝ)) • basisVec3 i = y := by
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    calc F y = F ((y + ((2 * P_box) * ((- (n : ℤ) : ℤ) : ℝ)) • basisVec3 i) +
            ((2 * P_box) * (n : ℝ)) • basisVec3 i) := by rw [heq]
      _ = F (y + ((2 * P_box) * ((- (n : ℤ) : ℤ) : ℝ)) • basisVec3 i) := hnat _ n

private lemma periodic_shift_vec3_all {P_box : ℝ} {F : Vec3 → ℝ}
    (hper : ∀ (y : Vec3) (i : Fin 3), F (y + (2 * P_box) • basisVec3 i) = F y)
    (y : Vec3) (k : Fin 3 → ℤ) :
    F (y + ∑ i : Fin 3, ((2 * P_box) * (k i : ℝ)) • basisVec3 i) = F y := by
  rw [Fin.sum_univ_three, ← add_assoc, ← add_assoc,
    periodic_shift_int_vec3 hper _ 2 (k 2),
    periodic_shift_int_vec3 hper _ 1 (k 1),
    periodic_shift_int_vec3 hper _ 0 (k 0)]

private lemma periodic_eq_at_periodicRep3 {P_box : ℝ} {F : Vec3 → ℝ}
    (hper : ∀ (y : Vec3) (i : Fin 3), F (y + (2 * P_box) • basisVec3 i) = F y)
    (x : Vec3) :
    F (periodicRep3 P_box x) = F x := by
  let k : Fin 3 → ℤ := fun i => Int.floor ((x i + P_box) / (2 * P_box))
  have hx : x = periodicRep3 P_box x + ∑ i : Fin 3, ((2 * P_box) * (k i : ℝ)) • basisVec3 i := by
    ext j
    dsimp only [periodicRep3, k]
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, basisVec3_apply]
    fin_cases j <;> simp
  conv_rhs => rw [hx]
  exact (periodic_shift_vec3_all hper (periodicRep3 P_box x) k).symm

/-- For any `(2 * P_box)`-periodic `F : Vec3 → ℝ`, `F (gridPoint3 P_box N (floorGrid3 P_box N x))`
equals `F x_near` for a point `x_near : Vec3` within distance `3 * h` of `x`. -/
private lemma periodic_gridPoint3_floorGrid3 {P_box : ℝ} (hP_box : 0 < P_box)
    (N : ℕ) [NeZero N] {F : Vec3 → ℝ}
    (hper : ∀ (y : Vec3) (i : Fin 3), F (y + (2 * P_box) • basisVec3 i) = F y)
    (x : Vec3) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    ∃ x_near : Vec3,
      F (gridPoint3 P_box N (floorGrid3 P_box N x)) = F x_near ∧
      ‖x - x_near‖ ≤ 3 * h := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  let q : Fin 3 → ℤ := fun i => Int.floor ((x i + P_box) / h)
  let x_near : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => -P_box + h * (q i : ℝ)
  have hdist : ‖x - x_near‖ ≤ 3 * h := by
    have hcoord : ∀ i : Fin 3, |x i - x_near i| ≤ h := by
      intro i
      dsimp only [x_near, q]
      simp only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv]
      set u : ℝ := (x i + P_box) / h
      have hlo : (Int.floor u : ℝ) * h ≤ x i + P_box := by
        have hm := mul_le_mul_of_nonneg_right (Int.floor_le u) hh_pos.le
        have hr : u * h = x i + P_box := by dsimp only [u]; field_simp [hh_pos.ne']
        rwa [hr] at hm
      have hhi : x i + P_box < ((Int.floor u : ℝ) + 1) * h := by
        have hm := mul_lt_mul_of_pos_right (Int.lt_floor_add_one u) hh_pos
        have hr : u * h = x i + P_box := by dsimp only [u]; field_simp [hh_pos.ne']
        rwa [hr] at hm
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖(x - x_near) i‖ ^ 2 ≤ (3 * h) ^ 2 := by
      have hi : ∀ i : Fin 3, ‖(x - x_near) i‖ ^ 2 ≤ h ^ 2 := by
        intro i; rw [PiLp.sub_apply, Real.norm_eq_abs]
        nlinarith [hcoord i, abs_nonneg (x i - x_near i), hh_pos]
      calc ∑ i : Fin 3, ‖(x - x_near) i‖ ^ 2
          ≤ ∑ _i : Fin 3, h ^ 2 := Finset.sum_le_sum fun i _ => hi i
        _ = 3 * h ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * h) ^ 2 := by nlinarith [sq_nonneg h]
    exact le_trans (Real.sqrt_le_sqrt hsum) (Real.sqrt_sq (by positivity)).le
  let m : Grid3 N := floorGrid3 P_box N x
  have hdvd : ∀ i : Fin 3, ∃ k : ℤ, q i - ((m i).val : ℤ) = (N : ℤ) * k := by
    intro i
    have hcast_eq : (((((m i).val : ℕ) : ℤ) : ZMod N)) = (q i : ZMod N) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp hcast_eq
  choose k_fn hk_fn using hdvd
  have hx_shift : x_near =
      gridPoint3 P_box N m + ∑ i : Fin 3, ((2 * P_box) * (k_fn i : ℝ)) • basisVec3 i := by
    ext j
    have hqj : (q j : ℝ) = ((m j).val : ℝ) + (N : ℝ) * (k_fn j : ℝ) := by
      have h1 : (q j : ℝ) - ((m j).val : ℝ) = (N : ℝ) * (k_fn j : ℝ) := by
        exact_mod_cast hk_fn j
      linarith
    have hNh : h * (N : ℝ) = 2 * P_box := by dsimp only [h]; field_simp [hN_pos.ne']
    have hxn : x_near j = -P_box + h * (q j : ℝ) := rfl
    have hgp : gridPoint3 P_box N m j = -P_box + ((m j).val : ℝ) * h := rfl
    have hmul : h * (((m j).val : ℝ) + (N : ℝ) * (k_fn j : ℝ)) =
        ((m j).val : ℝ) * h + 2 * P_box * (k_fn j : ℝ) := by
      calc h * (((m j).val : ℝ) + (N : ℝ) * (k_fn j : ℝ))
          = ((m j).val : ℝ) * h + (h * (N : ℝ)) * (k_fn j : ℝ) := by ring
        _ = ((m j).val : ℝ) * h + 2 * P_box * (k_fn j : ℝ) := by rw [hNh]
    simp only [PiLp.add_apply, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, hxn, hgp, hqj, hmul]
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj_cases with rfl | rfl | rfl <;> (simp; ring)
  refine ⟨x_near, ?_, hdist⟩
  rw [hx_shift, periodic_shift_vec3_all hper]

/-- Single-sequence Arzelà–Ascoli extraction on a compact metric space `[CompactSpace α]`. -/
private lemma exists_subseq_bcf_of_lip {α : Type*} [PseudoMetricSpace α] [CompactSpace α]
    (F : ℕ → α →ᵇ ℝ) {M L : ℝ} (hL_nn : 0 ≤ L)
    (hbd : ∀ (n : ℕ) (p : α), |F n p| ≤ M)
    (hlip : ∀ (n : ℕ) (p q : α), |F n p - F n q| ≤ L * dist p q) :
    ∃ (g : α →ᵇ ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (F ∘ ψ) atTop (𝓝 g) := by
  let A : Set (α →ᵇ ℝ) := Set.range F
  have hin : ∀ (f : α →ᵇ ℝ) (p : α), f ∈ A → f p ∈ Icc (-M) M := by
    rintro _ p ⟨n, rfl⟩
    exact abs_le.mp (hbd n p)
  have hequi : Equicontinuous ((↑) : A → α → ℝ) := by
    intro p₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    refine Metric.eventually_nhds_iff_ball.mpr
      ⟨ε / (L + 1), div_pos hε (by positivity), fun p hp ⟨_, n, rfl⟩ => ?_⟩
    rw [Metric.mem_ball, dist_comm] at hp
    rw [Real.dist_eq]
    have hl := hlip n p₀ p
    have hm : L * dist p₀ p < (L + 1) * (ε / (L + 1)) := by
      nlinarith [dist_nonneg (x := p₀) (y := p)]
    have hr : (L + 1) * (ε / (L + 1)) = ε := by field_simp [show (0 : ℝ) < L + 1 by positivity]
    linarith
  have hcpt : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A hin hequi
  obtain ⟨g, _, ψ, hψ_mono, hψ_tend⟩ :=
    hcpt.tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  exact ⟨g, ψ, hψ_mono, hψ_tend⟩

/-- Countable Cantor diagonal Arzelà–Ascoli extraction across any `[Countable ι] [Nonempty ι]`. -/
private lemma exists_diagonal_subseq_bcf {α : Type*} [PseudoMetricSpace α] [CompactSpace α]
    {ι : Type*} [Countable ι] [Nonempty ι]
    (F : ι → ℕ → α →ᵇ ℝ) (M L : ι → ℝ)
    (hL_nn : ∀ i : ι, 0 ≤ L i)
    (hbd : ∀ (i : ι) (n : ℕ) (p : α), |F i n p| ≤ M i)
    (hlip : ∀ (i : ι) (n : ℕ) (p q : α), |F i n p - F i n q| ≤ L i * dist p q) :
    ∃ (φ : ℕ → ℕ) (g_lim : ι → α →ᵇ ℝ),
      StrictMono φ ∧ ∀ i : ι, Tendsto (F i ∘ φ) atTop (𝓝 (g_lim i)) := by
  obtain ⟨e, he_surj⟩ := exists_surjective_nat ι
  have hstep : ∀ (k : ℕ) (ψ : {f : ℕ → ℕ // StrictMono f}),
      ∃ (g : α →ᵇ ℝ) (χ : ℕ → ℕ),
        StrictMono χ ∧ Tendsto (F (e k) ∘ ψ.1 ∘ χ) atTop (𝓝 g) := by
    intro k ψ
    exact exists_subseq_bcf_of_lip (fun n => F (e k) (ψ.1 n)) (hL_nn (e k))
      (fun n p => hbd (e k) (ψ.1 n) p) (fun n p q => hlip (e k) (ψ.1 n) p q)
  choose g_step χ_step hχ_mono hχ_tend using hstep
  let Ψ_sub : ℕ → {f : ℕ → ℕ // StrictMono f} := fun k =>
    Nat.recOn k ⟨id, strictMono_id⟩ fun k' prev =>
      ⟨prev.1 ∘ χ_step k' prev, prev.2.comp (hχ_mono k' prev)⟩
  let φ : ℕ → ℕ := fun n => (Ψ_sub n).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    dsimp only [φ, Ψ_sub, Function.comp_apply]
    have hge : n + 1 ≤ χ_step n (Ψ_sub n) (n + 1) := (hχ_mono n (Ψ_sub n)).id_le (n + 1)
    exact lt_of_lt_of_le ((Ψ_sub n).2 (Nat.lt_succ_self n)) ((Ψ_sub n).2.monotone hge)
  let rem : ℕ → ℕ → (ℕ → ℕ) := fun k m =>
    Nat.recOn m id fun m' prev => prev ∘ χ_step (k + m') (Ψ_sub (k + m'))
  have hrem_mono : ∀ k m : ℕ, StrictMono (rem k m) := by
    intro k m; induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hχ_mono (k + m) (Ψ_sub (k + m)))
  have hrem_eq : ∀ k m : ℕ, (Ψ_sub (k + m)).1 = (Ψ_sub k).1 ∘ rem k m := by
    intro k m; induction m with
    | zero => rfl
    | succ m ih =>
        have hkm : k + (m + 1) = (k + m) + 1 := by omega
        change (Ψ_sub (k + m)).1 ∘ χ_step (k + m) (Ψ_sub (k + m)) =
          (Ψ_sub k).1 ∘ (rem k m ∘ χ_step (k + m) (Ψ_sub (k + m)))
        rw [ih]; rfl
  have hθ_mono : ∀ k : ℕ, StrictMono (fun m : ℕ => rem (k + 1) m (k + 1 + m)) := by
    intro k
    refine strictMono_nat_of_lt_succ fun m => ?_
    change rem (k + 1) m (k + 1 + m) <
      rem (k + 1) m (χ_step (k + 1 + m) (Ψ_sub (k + 1 + m)) (k + 1 + (m + 1)))
    have hge : k + 1 + (m + 1) ≤
        χ_step (k + 1 + m) (Ψ_sub (k + 1 + m)) (k + 1 + (m + 1)) :=
      (hχ_mono _ _).id_le _
    exact (hrem_mono (k + 1) m) (lt_of_lt_of_le (by omega) hge)
  have hconv_k : ∀ k : ℕ,
      Tendsto (F (e k) ∘ φ) atTop (𝓝 (g_step k (Ψ_sub k))) := by
    intro k
    rw [← Filter.tendsto_add_atTop_iff_nat (k + 1)]
    have hfn : (fun m : ℕ => (F (e k) ∘ φ) (m + (k + 1))) =
        (F (e k) ∘ (Ψ_sub (k + 1)).1) ∘ (fun m : ℕ => rem (k + 1) m (k + 1 + m)) := by
      funext m
      have hadd : m + (k + 1) = (k + 1) + m := by omega
      dsimp only [Function.comp_apply, φ]
      rw [hadd, hrem_eq (k + 1) m]; rfl
    rw [hfn]
    exact (hχ_tend k (Ψ_sub k)).comp (hθ_mono k).tendsto_atTop
  choose k_of hk_of using he_surj
  refine ⟨φ, fun i => g_step (k_of i) (Ψ_sub (k_of i)), hφ_mono, fun i => ?_⟩
  have hc := hconv_k (k_of i)
  rwa [hk_of i] at hc

private lemma hasDerivAt_line_shift4 {f : SpacetimePt4 → ℝ} {z : SpacetimePt4} {μ : Fin 4}
    {t d : ℝ} (hd : HasDerivAt (fun s : ℝ => f ((z + t • basisE4 μ) + s • basisE4 μ)) d 0) :
    HasDerivAt (fun r : ℝ => f (z + r • basisE4 μ)) d t := by
  have hsub : HasDerivAt (fun r : ℝ => r - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  let F_line : ℝ → ℝ := fun s => f ((z + t • basisE4 μ) + s • basisE4 μ)
  let G_sub : ℝ → ℝ := fun r => r - t
  have hd' : HasDerivAt F_line d (G_sub t) := by dsimp only [F_line, G_sub]; rwa [sub_self]
  have hc := hd'.scomp t hsub
  rw [one_smul] at hc
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  dsimp only [Function.comp]
  congr 1; rw [add_assoc, ← add_smul, add_sub_cancel]

private lemma mkSpacetimePt4_zero_spatialPart4 (z : SpacetimePt4) :
    mkSpacetimePt4 (z 0) (spatialPart4 z) = z := by
  ext α; fin_cases α <;> rfl

private lemma mkSpacetimePt4_add_smul_spatial (s a : ℝ) (v : Vec3) (k : Fin 3) :
    mkSpacetimePt4 s (v + a • basisVec3 k) =
      mkSpacetimePt4 s v + a • basisE4 (spatialIdx4 k) := by
  ext μ
  have hμc : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hμc with rfl | rfl | rfl | rfl <;> rcases hkc with rfl | rfl | rfl <;>
    simp [mkSpacetimePt4, basisVec3, basisE4, spatialIdx4]

/-- Continuous coordinate partial derivatives on an open set `U ⊆ SpacetimePt4` imply joint
Fréchet differentiability `HasFDerivAt f (∑ μ, g μ z₀ • coordCLM4 μ) z₀`. -/
private lemma hasFDerivAt_of_continuous_partials4 {U : Set SpacetimePt4} (hU : IsOpen U)
    {f : SpacetimePt4 → ℝ} {g : Fin 4 → SpacetimePt4 → ℝ}
    (hd : ∀ z ∈ U, ∀ μ : Fin 4, HasDerivAt (fun t : ℝ => f (z + t • basisE4 μ)) (g μ z) 0)
    (hc : ∀ μ : Fin 4, ContinuousOn (g μ) U)
    {z₀ : SpacetimePt4} (hz₀ : z₀ ∈ U) :
    HasFDerivAt f (∑ μ : Fin 4, (g μ z₀) • coordCLM4 μ) z₀ := by
  let L : SpacetimePt4 →L[ℝ] ℝ := ∑ μ : Fin 4, (g μ z₀) • coordCLM4 μ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨r_U, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hcont_at : ∀ μ : Fin 4,
      ∃ δ > 0, ∀ w ∈ U, ‖w - z₀‖ < δ → |g μ w - g μ z₀| ≤ ε / 4 := by
    intro μ
    have hca : ContinuousAt (g μ) z₀ := (hc μ z₀ hz₀).continuousAt (hU.mem_nhds hz₀)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hca (ε / 4) (by positivity)
    exact ⟨δ, hδ_pos, fun w _ hw => by
      have h := hδ (by rwa [dist_eq_norm])
      rw [Real.dist_eq] at h; exact h.le⟩
  choose δ_fn hδ_pos hδ_bd using hcont_at
  let δ_min : ℝ := min (r_U / 5)
    (min (min (δ_fn 0 / 5) (δ_fn 1 / 5)) (min (δ_fn 2 / 5) (δ_fn 3 / 5)))
  have hδm_pos : 0 < δ_min := by
    dsimp only [δ_min]
    exact lt_min (by positivity)
      (lt_min (lt_min (div_pos (hδ_pos 0) (by norm_num)) (div_pos (hδ_pos 1) (by norm_num)))
              (lt_min (div_pos (hδ_pos 2) (by norm_num)) (div_pos (hδ_pos 3) (by norm_num))))
  have h4δ_lt_r : 4 * δ_min < r_U := by
    have h1 : δ_min ≤ r_U / 5 := min_le_left _ _
    linarith
  have h4δ_lt_μ : ∀ μ : Fin 4, 4 * δ_min < δ_fn μ := by
    intro μ
    have h2 : δ_min ≤ min (min (δ_fn 0 / 5) (δ_fn 1 / 5)) (min (δ_fn 2 / 5) (δ_fn 3 / 5)) :=
      min_le_right _ _
    have hμc : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
    rcases hμc with rfl | rfl | rfl | rfl
    · have h := le_trans h2 (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith [hδ_pos 0]
    · have h := le_trans h2 (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith [hδ_pos 1]
    · have h := le_trans h2 (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith [hδ_pos 2]
    · have h := le_trans h2 (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith [hδ_pos 3]
  filter_upwards [Metric.ball_mem_nhds (0 : SpacetimePt4) hδm_pos] with h hh_ball
  rw [Metric.mem_ball, dist_zero_right] at hh_ball
  have hcoord_le : ∀ μ : Fin 4, |h μ| ≤ ‖h‖ := by
    intro μ; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) h μ
  have hbasis_norm : ∀ μ : Fin 4, ‖basisE4 μ‖ = 1 := by
    intro μ
    rw [EuclideanSpace.norm_eq]
    fin_cases μ <;> simp [basisE4]
  let p : Fin 5 → SpacetimePt4 := fun k =>
    z₀ + ∑ μ ∈ Finset.univ.filter (fun μ : Fin 4 => μ.val < k.val), (h μ) • basisE4 μ
  have hp0 : p 0 = z₀ := by simp [p]
  have hp4 : p 4 = z₀ + h := by
    have hf4 : Finset.univ.filter (fun μ : Fin 4 => μ.val < (4 : Fin 5).val) = Finset.univ := by
      ext μ; simp
    dsimp only [p]; rw [hf4]; congr 1
    ext ν
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases ν <;> simp [basisE4]
  have hp_step : ∀ μ : Fin 4, p μ.succ = p μ.castSucc + (h μ) • basisE4 μ := by
    intro μ
    dsimp only [p]
    rw [add_assoc]; congr 1
    have hfilt : Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.succ.val) =
        insert μ (Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val)) := by
      ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
        · exact Or.inr h1
        · exact Or.inl (Fin.ext h2)
      · rintro (rfl | h1) <;> omega
    have hnot : μ ∉ Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val) := by
      simp [Fin.val_castSucc]
    rw [hfilt, Finset.sum_insert hnot, add_comm]
  have hseg_norm : ∀ (μ : Fin 4) (t : ℝ), t ∈ Set.uIcc 0 (h μ) →
      ‖(p μ.castSucc + t • basisE4 μ) - z₀‖ ≤ 4 * ‖h‖ := by
    intro μ t ht
    have ht_abs : |t| ≤ |h μ| := by
      rcases le_total 0 (h μ) with h0 | h0
      · rw [Set.uIcc_of_le h0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
      · rw [Set.uIcc_of_ge h0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
    have hsub : (p μ.castSucc + t • basisE4 μ) - z₀ =
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val), (h ν) • basisE4 ν) +
        t • basisE4 μ := by dsimp only [p]; abel
    rw [hsub]
    have hsum_norm :
        ‖∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val),
          (h ν) • basisE4 ν‖ ≤ 3 * ‖h‖ := by
      have hcard : (Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val)).card ≤ 3 := by
        fin_cases μ <;> decide
      calc ‖∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val),
              (h ν) • basisE4 ν‖
          ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val),
              ‖(h ν) • basisE4 ν‖ := norm_sum_le _ _
        _ ≤ ∑ _ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val), ‖h‖ := by
            refine Finset.sum_le_sum fun ν _ => ?_
            rw [norm_smul, Real.norm_eq_abs, hbasis_norm ν, mul_one]
            exact hcoord_le ν
        _ = ((Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val)).card : ℝ) * ‖h‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * ‖h‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg h)
    calc ‖(∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val),
            (h ν) • basisE4 ν) + t • basisE4 μ‖
        ≤ ‖∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν.val < μ.castSucc.val),
            (h ν) • basisE4 ν‖ + ‖t • basisE4 μ‖ := norm_add_le _ _
      _ ≤ 3 * ‖h‖ + ‖h‖ := by
          refine add_le_add hsum_norm ?_
          rw [norm_smul, Real.norm_eq_abs, hbasis_norm μ, mul_one]
          exact le_trans ht_abs (hcoord_le μ)
      _ = 4 * ‖h‖ := by ring
  have hstep_err : ∀ μ : Fin 4,
      |(f (p μ.succ) - f (p μ.castSucc)) - g μ z₀ * h μ| ≤ (ε / 4) * ‖h‖ := by
    intro μ
    let φ_fn : ℝ → ℝ := fun t => f (p μ.castSucc + t • basisE4 μ) - g μ z₀ * t
    have hφ_d : ∀ t ∈ Set.uIcc 0 (h μ),
        HasDerivAt φ_fn (g μ (p μ.castSucc + t • basisE4 μ) - g μ z₀) t ∧
        |g μ (p μ.castSucc + t • basisE4 μ) - g μ z₀| ≤ ε / 4 := by
      intro t ht
      have hnm := le_trans (hseg_norm μ t ht) (by linarith : 4 * ‖h‖ ≤ 4 * δ_min)
      have hw_U : p μ.castSucc + t • basisE4 μ ∈ U :=
        hrU_sub (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
      have hcomp : HasDerivAt (fun r : ℝ => f (p μ.castSucc + r • basisE4 μ))
          (g μ (p μ.castSucc + t • basisE4 μ)) t :=
        hasDerivAt_line_shift4 (hd (p μ.castSucc + t • basisE4 μ) hw_U μ)
      have hd_lin : HasDerivAt (fun r : ℝ => g μ z₀ * r) (g μ z₀) t := by
        simpa using (hasDerivAt_id t).const_mul (g μ z₀)
      exact ⟨hcomp.sub hd_lin, hδ_bd μ _ hw_U (lt_of_le_of_lt hnm (h4δ_lt_μ μ))⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ_fn) (f' := fun t => g μ (p μ.castSucc + t • basisE4 μ) - g μ z₀)
      (C := ε / 4) (s := Set.uIcc 0 (h μ))
      (fun t ht => (hφ_d t ht).1.hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact (hφ_d t ht).2)
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
    have hdiff_φ : φ_fn (h μ) - φ_fn 0 = (f (p μ.succ) - f (p μ.castSucc)) - g μ z₀ * h μ := by
      dsimp only [φ_fn]; rw [hp_step μ, zero_smul, add_zero, mul_zero, sub_zero]; ring
    rw [hdiff_φ] at hmv
    exact le_trans hmv (mul_le_mul_of_nonneg_left (hcoord_le μ) (by positivity))
  have htel : f (z₀ + h) - f z₀ - L h =
      ∑ μ : Fin 4, ((f (p μ.succ) - f (p μ.castSucc)) - g μ z₀ * h μ) := by
    have hLh : L h = g 0 z₀ * h 0 + g 1 z₀ * h 1 + g 2 z₀ * h 2 + g 3 z₀ * h 3 := by
      dsimp only [L]
      rw [_root_.sum_apply]
      simp only [Fin.sum_univ_four, _root_.smul_apply, smul_eq_mul]
      rfl
    have hrhs : ∑ μ : Fin 4, ((f (p μ.succ) - f (p μ.castSucc)) - g μ z₀ * h μ) =
        (f (p 4) - f (p 0)) - (g 0 z₀ * h 0 + g 1 z₀ * h 1 + g 2 z₀ * h 2 + g 3 z₀ * h 3) := by
      simp only [Fin.sum_univ_four]
      have s0 : (0 : Fin 4).succ = 1 := rfl
      have c0 : (0 : Fin 4).castSucc = 0 := rfl
      have s1 : (1 : Fin 4).succ = 2 := rfl
      have c1 : (1 : Fin 4).castSucc = 1 := rfl
      have s2 : (2 : Fin 4).succ = 3 := rfl
      have c2 : (2 : Fin 4).castSucc = 2 := rfl
      have s3 : (3 : Fin 4).succ = 4 := rfl
      have c3 : (3 : Fin 4).castSucc = 3 := rfl
      rw [s0, c0, s1, c1, s2, c2, s3, c3]; ring
    rw [hLh, hrhs, hp4, hp0]
  rw [Real.norm_eq_abs, htel]
  calc |∑ μ : Fin 4, ((f (p μ.succ) - f (p μ.castSucc)) - g μ z₀ * h μ)|
      ≤ ∑ μ : Fin 4, |(f (p μ.succ) - f (p μ.castSucc)) - g μ z₀ * h μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _μ : Fin 4, ((ε / 4) * ‖h‖) := Finset.sum_le_sum fun μ _ => hstep_err μ
    _ = ε * ‖h‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- `ContDiffOn ℝ (m : ℕ)` on all 4 coordinate partials upgrades `f` to `ContDiffOn ℝ (m + 1 : ℕ)`
on any open set `U ⊆ SpacetimePt4`. -/
private lemma contDiffOn_succ_of_partials4 {U : Set SpacetimePt4} (hU : IsOpen U)
    {m : ℕ} {f : SpacetimePt4 → ℝ} {g : Fin 4 → SpacetimePt4 → ℝ}
    (hd : ∀ z ∈ U, ∀ μ : Fin 4, HasDerivAt (fun t : ℝ => f (z + t • basisE4 μ)) (g μ z) 0)
    (hg : ∀ μ : Fin 4, ContDiffOn ℝ (m : ℕ) (g μ) U) :
    ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f U := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  have hdiff : DifferentiableOn ℝ f U := fun z hz =>
    (hasFDerivAt_of_continuous_partials4 hU hd (fun μ => (hg μ).continuousOn) hz).differentiableAt.differentiableWithinAt
  refine ⟨hdiff, ⟨fun h => by simp at h, ?_⟩⟩
  let L_fn : SpacetimePt4 → (SpacetimePt4 →L[ℝ] ℝ) :=
    fun z => ∑ μ : Fin 4, (g μ z) • coordCLM4 μ
  have hL_cd : ContDiffOn ℝ (m : ℕ) L_fn U :=
    ContDiffOn.sum fun μ _ => (hg μ).smul contDiffOn_const
  refine hL_cd.congr fun z hz => ?_
  exact (hasFDerivAt_of_continuous_partials4 hU hd (fun μ => (hg μ).continuousOn) hz).fderiv

/-- 2D Clairaut / Schwarz lemma on `SpacetimePt4`: if `∂_0 f = g`, `∂_ν f = h` locally near `z₀ ∈ U`,
and `∂_ν g = k` with `k` continuous at `z₀`, then `∂_0 h = k` at `z₀`. -/
private lemma clairaut_partials4 {U : Set SpacetimePt4} (hU : IsOpen U)
    {f g h k : SpacetimePt4 → ℝ} (ν : Fin 4)
    (hd0 : ∀ z ∈ U, HasDerivAt (fun t : ℝ => f (z + t • basisE4 0)) (g z) 0)
    (hdν : ∀ z ∈ U, HasDerivAt (fun r : ℝ => f (z + r • basisE4 ν)) (h z) 0)
    (hdgν : ∀ z ∈ U, HasDerivAt (fun r : ℝ => g (z + r • basisE4 ν)) (k z) 0)
    (hk_cont : ContinuousOn k U)
    {z₀ : SpacetimePt4} (hz₀ : z₀ ∈ U) :
    HasDerivAt (fun t : ℝ => h (z₀ + t • basisE4 0)) (k z₀) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨r_U, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hca : ContinuousAt k z₀ := (hk_cont z₀ hz₀).continuousAt (hU.mem_nhds hz₀)
  obtain ⟨δ_k, hδk_pos, hδk⟩ := Metric.continuousAt_iff.mp hca (ε / 2) (by positivity)
  let δ : ℝ := min (r_U / 3) (δ_k / 3)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hbasis_norm : ∀ μ : Fin 4, ‖basisE4 μ‖ = 1 := by
    intro μ; rw [EuclideanSpace.norm_eq]; fin_cases μ <;> simp [basisE4]
  have hbox_norm : ∀ a b : ℝ, |a| ≤ δ → |b| ≤ δ →
      ‖(z₀ + a • basisE4 0 + b • basisE4 ν) - z₀‖ < min r_U δ_k := by
    intro a b ha hb
    have hsub : (z₀ + a • basisE4 0 + b • basisE4 ν) - z₀ = a • basisE4 0 + b • basisE4 ν := by abel
    rw [hsub]
    have hnm : ‖a • basisE4 0 + b • basisE4 ν‖ ≤ 2 * δ := by
      calc ‖a • basisE4 0 + b • basisE4 ν‖
          ≤ ‖a • basisE4 0‖ + ‖b • basisE4 ν‖ := norm_add_le _ _
        _ = |a| + |b| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              hbasis_norm 0, hbasis_norm ν, mul_one, mul_one]
        _ ≤ 2 * δ := by linarith
    refine lt_min ?_ ?_
    · have : δ ≤ r_U / 3 := min_le_left _ _; linarith
    · have : δ ≤ δ_k / 3 := min_le_right _ _; linarith
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with Δt hΔt_ball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hΔt_ball
  rw [zero_add, smul_eq_mul, mul_comm Δt (k z₀), Real.norm_eq_abs, Real.norm_eq_abs]
  have hrect : ∀ Δy ∈ Ioo (0 : ℝ) δ,
      |((f (z₀ + Δt • basisE4 0 + Δy • basisE4 ν) - f (z₀ + Δt • basisE4 0)) / Δy -
        (f (z₀ + Δy • basisE4 ν) - f z₀) / Δy) - k z₀ * Δt| ≤ (ε / 2) * |Δt| := by
    intro Δy hΔy
    have hΔy_pos : 0 < Δy := hΔy.1
    have hΔy_abs : |Δy| ≤ δ := by rw [abs_of_pos hΔy_pos]; exact hΔy.2.le
    have hg_inc : ∀ t ∈ Set.uIcc 0 Δt,
        |(g (z₀ + t • basisE4 0 + Δy • basisE4 ν) - g (z₀ + t • basisE4 0)) - k z₀ * Δy| ≤
        (ε / 2) * Δy := by
      intro t ht
      have ht_abs : |t| ≤ δ := by
        rcases le_total 0 Δt with h0 | h0
        · rw [Set.uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1]
          exact le_trans ht.2 (by rwa [abs_of_nonneg h0] at hΔt_ball |> le_of_lt)
        · rw [Set.uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2]
          have : -Δt ≤ δ := by rw [abs_of_nonpos h0] at hΔt_ball; linarith
          linarith [ht.1]
      let ψ : ℝ → ℝ := fun y => g (z₀ + t • basisE4 0 + y • basisE4 ν) - k z₀ * y
      have hψ_d : ∀ y ∈ Icc 0 Δy,
          HasDerivAt ψ (k (z₀ + t • basisE4 0 + y • basisE4 ν) - k z₀) y ∧
          |k (z₀ + t • basisE4 0 + y • basisE4 ν) - k z₀| ≤ ε / 2 := by
        intro y hy
        have hy_abs : |y| ≤ δ := by rw [abs_of_nonneg hy.1]; exact le_trans hy.2 hΔy.2.le
        have hnm := hbox_norm t y ht_abs hy_abs
        have hw_U : z₀ + t • basisE4 0 + y • basisE4 ν ∈ U :=
          hrU_sub (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hnm (min_le_left _ _))
        have hdk : |k (z₀ + t • basisE4 0 + y • basisE4 ν) - k z₀| ≤ ε / 2 := by
          have h := hδk (by rw [dist_eq_norm]; exact lt_of_lt_of_le hnm (min_le_right _ _))
          rw [Real.dist_eq] at h; exact h.le
        have htr : HasDerivAt (fun r : ℝ => g (z₀ + t • basisE4 0 + r • basisE4 ν))
            (k (z₀ + t • basisE4 0 + y • basisE4 ν)) y :=
          hasDerivAt_line_shift4 (hdgν (z₀ + t • basisE4 0 + y • basisE4 ν) hw_U)
        exact ⟨htr.sub (by simpa using (hasDerivAt_id y).const_mul (k z₀)), hdk⟩
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ) (f' := fun y => k (z₀ + t • basisE4 0 + y • basisE4 ν) - k z₀)
        (C := ε / 2) (s := Icc 0 Δy)
        (fun y hy => (hψ_d y hy).1.hasDerivWithinAt)
        (fun y hy => by rw [Real.norm_eq_abs]; exact (hψ_d y hy).2)
        (convex_Icc 0 Δy) ⟨le_rfl, hΔy_pos.le⟩ ⟨hΔy_pos.le, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hΔy_pos] at hmv
      have heq_ψ : ψ Δy - ψ 0 =
          (g (z₀ + t • basisE4 0 + Δy • basisE4 ν) - g (z₀ + t • basisE4 0)) - k z₀ * Δy := by
        dsimp only [ψ]; rw [zero_smul, add_zero, mul_zero, sub_zero]; ring
      rwa [heq_ψ] at hmv
    let φ : ℝ → ℝ := fun t =>
      (f (z₀ + t • basisE4 0 + Δy • basisE4 ν) - f (z₀ + t • basisE4 0)) - (k z₀ * Δy) * t
    have hφ_d : ∀ t ∈ Set.uIcc 0 Δt,
        HasDerivAt φ
          ((g (z₀ + t • basisE4 0 + Δy • basisE4 ν) - g (z₀ + t • basisE4 0)) - k z₀ * Δy) t := by
      intro t ht
      have ht_abs : |t| ≤ δ := by
        rcases le_total 0 Δt with h0 | h0
        · rw [Set.uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1]
          exact le_trans ht.2 (by rw [abs_of_nonneg h0] at hΔt_ball; exact hΔt_ball.le)
        · rw [Set.uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2]
          have : -Δt ≤ δ := by rw [abs_of_nonpos h0] at hΔt_ball; linarith
          linarith [ht.1]
      have hw1_U : z₀ + t • basisE4 0 + Δy • basisE4 ν ∈ U :=
        hrU_sub (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le (hbox_norm t Δy ht_abs hΔy_abs) (min_le_left _ _))
      have hw0_U : z₀ + t • basisE4 0 ∈ U := by
        have hnm := hbox_norm t 0 ht_abs (by simp [hδ_pos.le])
        rw [zero_smul, add_zero] at hnm
        exact hrU_sub (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hnm (min_le_left _ _))
      have htr1_raw : HasDerivAt (fun r : ℝ => f ((z₀ + Δy • basisE4 ν) + r • basisE4 0))
          (g (z₀ + t • basisE4 0 + Δy • basisE4 ν)) t := by
        have hw1' : (z₀ + Δy • basisE4 ν) + t • basisE4 0 = z₀ + t • basisE4 0 + Δy • basisE4 ν := by abel
        have hd1 := hasDerivAt_line_shift4 (hd0 ((z₀ + Δy • basisE4 ν) + t • basisE4 0) (by rwa [hw1']))
        rwa [hw1'] at hd1
      have htr1 : HasDerivAt (fun r : ℝ => f (z₀ + r • basisE4 0 + Δy • basisE4 ν))
          (g (z₀ + t • basisE4 0 + Δy • basisE4 ν)) t :=
        htr1_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
          dsimp only; congr 1; abel)
      have htr0 : HasDerivAt (fun r : ℝ => f (z₀ + r • basisE4 0)) (g (z₀ + t • basisE4 0)) t :=
        hasDerivAt_line_shift4 (hd0 (z₀ + t • basisE4 0) hw0_U)
      exact (htr1.sub htr0).sub (by simpa using (hasDerivAt_id t).const_mul (k z₀ * Δy))
    have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ)
      (f' := fun t => (g (z₀ + t • basisE4 0 + Δy • basisE4 ν) - g (z₀ + t • basisE4 0)) - k z₀ * Δy)
      (C := (ε / 2) * Δy) (s := Set.uIcc 0 Δt)
      (fun t ht => (hφ_d t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hg_inc t ht)
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv2
    have hφ_diff : φ Δt - φ 0 =
        Δy * (((f (z₀ + Δt • basisE4 0 + Δy • basisE4 ν) - f (z₀ + Δt • basisE4 0)) / Δy -
          (f (z₀ + Δy • basisE4 ν) - f z₀) / Δy) - k z₀ * Δt) := by
      dsimp only [φ]
      rw [zero_smul, add_zero, mul_zero, sub_zero]
      field_simp [hΔy_pos.ne']; ring
    rw [hφ_diff, abs_mul, abs_of_pos hΔy_pos] at hmv2
    have hm := mul_le_mul_of_nonneg_left hmv2 (inv_nonneg.mpr hΔy_pos.le)
    have hl : Δy⁻¹ * (Δy * |((f (z₀ + Δt • basisE4 0 + Δy • basisE4 ν) - f (z₀ + Δt • basisE4 0)) / Δy -
        (f (z₀ + Δy • basisE4 ν) - f z₀) / Δy) - k z₀ * Δt|) =
        |((f (z₀ + Δt • basisE4 0 + Δy • basisE4 ν) - f (z₀ + Δt • basisE4 0)) / Δy -
          (f (z₀ + Δy • basisE4 ν) - f z₀) / Δy) - k z₀ * Δt| := by
      field_simp [hΔy_pos.ne']
    have hr : Δy⁻¹ * ((ε / 2) * Δy * |Δt|) = (ε / 2) * |Δt| := by
      field_simp [hΔy_pos.ne']
    rw [hl, hr] at hm
    exact hm
  have hz_Δt_U : z₀ + Δt • basisE4 0 ∈ U := by
    have hnm := hbox_norm Δt 0 hΔt_ball.le (by simp [hδ_pos.le])
    rw [zero_smul, add_zero] at hnm
    exact hrU_sub (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hnm (min_le_left _ _))
  have hsl1 : Tendsto (fun Δy : ℝ =>
      (f (z₀ + Δt • basisE4 0 + Δy • basisE4 ν) - f (z₀ + Δt • basisE4 0)) / Δy)
      (𝓝[>] 0) (𝓝 (h (z₀ + Δt • basisE4 0))) := by
    have hs := (hdν (z₀ + Δt • basisE4 0) hz_Δt_U).tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using hs
  have hsl0 : Tendsto (fun Δy : ℝ => (f (z₀ + Δy • basisE4 ν) - f z₀) / Δy)
      (𝓝[>] 0) (𝓝 (h z₀)) := by
    have hs := (hdν z₀ hz₀).tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using hs
  have htend_abs : Tendsto (fun Δy : ℝ =>
      |((f (z₀ + Δt • basisE4 0 + Δy • basisE4 ν) - f (z₀ + Δt • basisE4 0)) / Δy -
        (f (z₀ + Δy • basisE4 ν) - f z₀) / Δy) - k z₀ * Δt|)
      (𝓝[>] 0) (𝓝 (|h (z₀ + Δt • basisE4 0) - h z₀ - k z₀ * Δt|)) :=
    ((hsl1.sub hsl0).sub tendsto_const_nhds).abs
  have hev_le : ∀ᶠ Δy in 𝓝[>] (0 : ℝ),
      |((f (z₀ + Δt • basisE4 0 + Δy • basisE4 ν) - f (z₀ + Δt • basisE4 0)) / Δy -
        (f (z₀ + Δy • basisE4 ν) - f z₀) / Δy) - k z₀ * Δt| ≤ (ε / 2) * |Δt| := by
    have hmem : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
    filter_upwards [hmem] with Δy hΔy using hrect Δy hΔy
  have hlim_le := le_of_tendsto htend_abs hev_le
  rw [zero_smul, add_zero]
  nlinarith [abs_nonneg Δt, hlim_le]

/-- Inductive spatial jet smoothness of order `K` on `U ⊆ SpacetimePt4`. -/
def SpatialJetSmooth : ℕ → Set SpacetimePt4 → (SpacetimePt4 → ℝ) → Prop
  | 0, U, f => ContinuousOn f U
  | K + 1, U, f =>
      ContinuousOn f U ∧
      ∀ i : Fin 3, ∃ f_i : SpacetimePt4 → ℝ,
        (∀ z ∈ U, HasDerivAt (fun r : ℝ => f (z + r • basisE4 (spatialIdx4 i))) (f_i z) 0) ∧
        SpatialJetSmooth K U f_i

private lemma SpatialJetSmooth.continuousOn {K : ℕ} {U : Set SpacetimePt4} {f : SpacetimePt4 → ℝ}
    (hf : SpatialJetSmooth K U f) : ContinuousOn f U := by
  cases K with
  | zero => exact hf
  | succ _ => exact hf.1

private lemma SpatialJetSmooth.step_down {K : ℕ} {U : Set SpacetimePt4} {f : SpacetimePt4 → ℝ}
    (hf : SpatialJetSmooth (K + 1) U f) : SpatialJetSmooth K U f := by
  induction K generalizing f with
  | zero => exact hf.1
  | succ K ih =>
      refine ⟨hf.1, fun i => ?_⟩
      obtain ⟨f_i, hd, hs⟩ := hf.2 i
      exact ⟨f_i, hd, ih hs⟩

private lemma SpatialJetSmooth.congr_on {K : ℕ} {U : Set SpacetimePt4} (hU : IsOpen U)
    {f g : SpacetimePt4 → ℝ} (hfg : ∀ z ∈ U, f z = g z)
    (hf : SpatialJetSmooth K U f) : SpatialJetSmooth K U g := by
  induction K generalizing f g with
  | zero => exact hf.congr fun z hz => (hfg z hz).symm
  | succ K ih =>
      refine ⟨hf.1.congr fun z hz => (hfg z hz).symm, fun i => ?_⟩
      obtain ⟨f_i, hd, hs⟩ := hf.2 i
      refine ⟨f_i, fun z hz => ?_, hs⟩
      have hev : (fun r : ℝ => f (z + r • basisE4 (spatialIdx4 i))) =ᶠ[𝓝 0]
          fun r : ℝ => g (z + r • basisE4 (spatialIdx4 i)) := by
        have hc : Continuous (fun r : ℝ => z + r • basisE4 (spatialIdx4 i)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0 : z + (0 : ℝ) • basisE4 (spatialIdx4 i) ∈ U := by simpa using hz
        filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)] with r hr
        exact hfg _ hr
      exact (hd z hz).congr_of_eventuallyEq hev.symm

private lemma SpatialJetSmooth.deriv_eq {K : ℕ} {U : Set SpacetimePt4} (hU : IsOpen U)
    {f g : SpacetimePt4 → ℝ} {i : Fin 3}
    (hf : SpatialJetSmooth (K + 1) U f)
    (hd : ∀ z ∈ U, HasDerivAt (fun r : ℝ => f (z + r • basisE4 (spatialIdx4 i))) (g z) 0) :
    SpatialJetSmooth K U g := by
  obtain ⟨f_i, hdf_i, hsf_i⟩ := hf.2 i
  exact hsf_i.congr_on hU fun z hz => (hdf_i z hz).unique (hd z hz)

private lemma SpatialJetSmooth.const (K : ℕ) (U : Set SpacetimePt4) (c : ℝ) :
    SpatialJetSmooth K U (fun _ => c) := by
  induction K generalizing c with
  | zero => exact continuousOn_const
  | succ K ih =>
      exact ⟨continuousOn_const, fun _ => ⟨fun _ => 0, fun _ _ => hasDerivAt_const 0 c, ih 0⟩⟩

private lemma hasDerivAt_pderivE4_dir {U : Set SpacetimePt4} (hU : IsOpen U)
    {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ (1 : ℕ) f U)
    {z : SpacetimePt4} (hz : z ∈ U) (μ : Fin 4) :
    HasDerivAt (fun r : ℝ => f (z + r • basisE4 μ)) (pderivE4 μ f z) 0 := by
  have hdf : HasFDerivAt f (fderiv ℝ f z) z :=
    (differentiableAt_of_contDiffOn hU le_rfl hf hz).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => z + r • basisE4 μ) (basisE4 μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisE4 μ)).const_add z
  have h0 : z + (0 : ℝ) • basisE4 μ = z := by simp
  have hdf0 : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • basisE4 μ) := by
    rwa [h0]
  exact hdf0.comp_hasDerivAt 0 hline

private lemma SpatialJetSmooth.of_contDiffOn {U : Set SpacetimePt4} (hU : IsOpen U)
    (K : ℕ) {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    SpatialJetSmooth K U f := by
  induction K generalizing f with
  | zero => exact hf.continuousOn
  | succ K ih =>
      refine ⟨hf.continuousOn, fun i => ⟨pderivE4 (spatialIdx4 i) f, ?_, ?_⟩⟩
      · exact fun z hz => hasDerivAt_pderivE4_dir hU (hf.of_le (by simp)) hz (spatialIdx4 i)
      · exact ih (contDiffOn_pderivE4_top hU hf (spatialIdx4 i))

private lemma SpatialJetSmooth.add {K : ℕ} {U : Set SpacetimePt4}
    {f g : SpacetimePt4 → ℝ} (hf : SpatialJetSmooth K U f) (hg : SpatialJetSmooth K U g) :
    SpatialJetSmooth K U (fun z => f z + g z) := by
  induction K generalizing f g with
  | zero => exact ContinuousOn.add hf hg
  | succ K ih =>
      refine ⟨hf.1.add hg.1, fun i => ?_⟩
      obtain ⟨f_i, hdf, hsf⟩ := hf.2 i
      obtain ⟨g_i, hdg, hsg⟩ := hg.2 i
      exact ⟨fun z => f_i z + g_i z, fun z hz => (hdf z hz).add (hdg z hz), ih hsf hsg⟩

private lemma SpatialJetSmooth.neg {K : ℕ} {U : Set SpacetimePt4}
    {f : SpacetimePt4 → ℝ} (hf : SpatialJetSmooth K U f) :
    SpatialJetSmooth K U (fun z => - f z) := by
  induction K generalizing f with
  | zero => exact ContinuousOn.neg hf
  | succ K ih =>
      refine ⟨hf.1.neg, fun i => ?_⟩
      obtain ⟨f_i, hdf, hsf⟩ := hf.2 i
      exact ⟨fun z => - f_i z, fun z hz => (hdf z hz).neg, ih hsf⟩

private lemma SpatialJetSmooth.sub {K : ℕ} {U : Set SpacetimePt4}
    {f g : SpacetimePt4 → ℝ} (hf : SpatialJetSmooth K U f) (hg : SpatialJetSmooth K U g) :
    SpatialJetSmooth K U (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private lemma SpatialJetSmooth.mul {K : ℕ} {U : Set SpacetimePt4}
    {f g : SpacetimePt4 → ℝ} (hf : SpatialJetSmooth K U f) (hg : SpatialJetSmooth K U g) :
    SpatialJetSmooth K U (fun z => f z * g z) := by
  induction K generalizing f g with
  | zero => exact ContinuousOn.mul hf hg
  | succ K ih =>
      refine ⟨ContinuousOn.mul hf.1 hg.1, fun i => ?_⟩
      obtain ⟨f_i, hdf, hsf⟩ := hf.2 i
      obtain ⟨g_i, hdg, hsg⟩ := hg.2 i
      refine ⟨fun z => f_i z * g z + f z * g_i z, ?_,
        (ih hsf (SpatialJetSmooth.step_down hg)).add (ih (SpatialJetSmooth.step_down hf) hsg)⟩
      intro z hz
      have h0 : z + (0 : ℝ) • basisE4 (spatialIdx4 i) = z := by simp
      have hm := (hdf z hz).mul (hdg z hz)
      rw [h0] at hm
      exact hm

private lemma SpatialJetSmooth.inv {K : ℕ} {U : Set SpacetimePt4}
    {f : SpacetimePt4 → ℝ} (hf : SpatialJetSmooth K U f) (hne : ∀ z ∈ U, f z ≠ 0) :
    SpatialJetSmooth K U (fun z => (f z)⁻¹) := by
  induction K generalizing f with
  | zero => exact hf.inv₀ hne
  | succ K ih =>
      refine ⟨hf.1.inv₀ hne, fun i => ?_⟩
      obtain ⟨f_i, hdf, hsf⟩ := hf.2 i
      have hinvK : SpatialJetSmooth K U (fun z => (f z)⁻¹) := ih (SpatialJetSmooth.step_down hf) hne
      refine ⟨fun z => - (f_i z * ((f z)⁻¹ * (f z)⁻¹)), ?_,
        (hsf.mul (hinvK.mul hinvK)).neg⟩
      intro z hz
      have h0 : z + (0 : ℝ) • basisE4 (spatialIdx4 i) = z := by simp
      have hd_inv := (hdf z hz).inv (by rw [h0]; exact hne z hz)
      rw [h0] at hd_inv
      have halg : -f_i z / f z ^ 2 = - (f_i z * ((f z)⁻¹ * (f z)⁻¹)) := by
        field_simp [hne z hz]
      rwa [halg] at hd_inv

private lemma SpatialJetSmooth.finset_sum {ι : Type*} (S : Finset ι) {K : ℕ} {U : Set SpacetimePt4}
    {f : ι → SpacetimePt4 → ℝ} (hf : ∀ a ∈ S, SpatialJetSmooth K U (f a)) :
    SpatialJetSmooth K U (fun z => ∑ a ∈ S, f a z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using SpatialJetSmooth.const K U 0
  | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Inductive time-plus-all-spatial smoothness of order `M` on `U ⊆ SpacetimePt4`:
`f` has up to `M` continuous time derivatives `∂_0^m f` (`m ≤ M`), each possessing continuous
spatial partial derivatives of ALL orders on `U`. -/
def TimeSpatialSmooth : ℕ → Set SpacetimePt4 → (SpacetimePt4 → ℝ) → Prop
  | 0, U, f => ∀ K : ℕ, SpatialJetSmooth K U f
  | M + 1, U, f =>
      (∀ K : ℕ, SpatialJetSmooth K U f) ∧
      ∃ f_0 : SpacetimePt4 → ℝ,
        (∀ z ∈ U, HasDerivAt (fun r : ℝ => f (z + r • basisE4 0)) (f_0 z) 0) ∧
        TimeSpatialSmooth M U f_0

private lemma TimeSpatialSmooth.spatial_all {M : ℕ} {U : Set SpacetimePt4} {f : SpacetimePt4 → ℝ}
    (hf : TimeSpatialSmooth M U f) (K : ℕ) : SpatialJetSmooth K U f := by
  cases M with
  | zero => exact hf K
  | succ _ => exact hf.1 K

private lemma TimeSpatialSmooth.step_down {M : ℕ} {U : Set SpacetimePt4} {f : SpacetimePt4 → ℝ}
    (hf : TimeSpatialSmooth (M + 1) U f) : TimeSpatialSmooth M U f := by
  induction M generalizing f with
  | zero => exact hf.1
  | succ M ih =>
      obtain ⟨hsp, f_0, hd0, hts0⟩ := hf
      exact ⟨hsp, f_0, hd0, ih hts0⟩

private lemma TimeSpatialSmooth.congr_on {M : ℕ} {U : Set SpacetimePt4} (hU : IsOpen U)
    {f g : SpacetimePt4 → ℝ} (hfg : ∀ z ∈ U, f z = g z)
    (hf : TimeSpatialSmooth M U f) : TimeSpatialSmooth M U g := by
  induction M generalizing f g with
  | zero => exact fun K => (hf K).congr_on hU hfg
  | succ M ih =>
      obtain ⟨hsp, f_0, hd0, hts0⟩ := hf
      refine ⟨fun K => (hsp K).congr_on hU hfg, f_0, fun z hz => ?_, hts0⟩
      have hev : (fun r : ℝ => f (z + r • basisE4 0)) =ᶠ[𝓝 0]
          fun r : ℝ => g (z + r • basisE4 0) := by
        have hc : Continuous (fun r : ℝ => z + r • basisE4 0) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0 : z + (0 : ℝ) • basisE4 0 ∈ U := by simpa using hz
        filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)] with r hr
        exact hfg _ hr
      exact (hd0 z hz).congr_of_eventuallyEq hev.symm

private lemma TimeSpatialSmooth.const (M : ℕ) (U : Set SpacetimePt4) (c : ℝ) :
    TimeSpatialSmooth M U (fun _ => c) := by
  induction M generalizing c with
  | zero => exact fun K => SpatialJetSmooth.const K U c
  | succ M ih =>
      exact ⟨fun K => SpatialJetSmooth.const K U c,
        fun _ => 0, fun _ _ => hasDerivAt_const 0 c, ih 0⟩

private lemma TimeSpatialSmooth.of_contDiffOn {U : Set SpacetimePt4} (hU : IsOpen U)
    (M : ℕ) {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    TimeSpatialSmooth M U f := by
  induction M generalizing f with
  | zero => exact fun K => SpatialJetSmooth.of_contDiffOn hU K hf
  | succ M ih =>
      refine ⟨fun K => SpatialJetSmooth.of_contDiffOn hU K hf,
        pderivE4 0 f, ?_, ih (contDiffOn_pderivE4_top hU hf 0)⟩
      exact fun z hz => hasDerivAt_pderivE4_dir hU (hf.of_le (by simp)) hz 0

private lemma TimeSpatialSmooth.add {M : ℕ} {U : Set SpacetimePt4}
    {f g : SpacetimePt4 → ℝ} (hf : TimeSpatialSmooth M U f) (hg : TimeSpatialSmooth M U g) :
    TimeSpatialSmooth M U (fun z => f z + g z) := by
  induction M generalizing f g with
  | zero => exact fun K => (hf K).add (hg K)
  | succ M ih =>
      obtain ⟨hspf, f_0, hdf, htsf⟩ := hf
      obtain ⟨hspg, g_0, hdg, htsg⟩ := hg
      exact ⟨fun K => (hspf K).add (hspg K), fun z => f_0 z + g_0 z,
        fun z hz => (hdf z hz).add (hdg z hz), ih htsf htsg⟩

private lemma TimeSpatialSmooth.neg {M : ℕ} {U : Set SpacetimePt4}
    {f : SpacetimePt4 → ℝ} (hf : TimeSpatialSmooth M U f) :
    TimeSpatialSmooth M U (fun z => - f z) := by
  induction M generalizing f with
  | zero => exact fun K => (hf K).neg
  | succ M ih =>
      obtain ⟨hspf, f_0, hdf, htsf⟩ := hf
      exact ⟨fun K => (hspf K).neg, fun z => - f_0 z,
        fun z hz => (hdf z hz).neg, ih htsf⟩

private lemma TimeSpatialSmooth.sub {M : ℕ} {U : Set SpacetimePt4}
    {f g : SpacetimePt4 → ℝ} (hf : TimeSpatialSmooth M U f) (hg : TimeSpatialSmooth M U g) :
    TimeSpatialSmooth M U (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private lemma TimeSpatialSmooth.mul {M : ℕ} {U : Set SpacetimePt4}
    {f g : SpacetimePt4 → ℝ} (hf : TimeSpatialSmooth M U f) (hg : TimeSpatialSmooth M U g) :
    TimeSpatialSmooth M U (fun z => f z * g z) := by
  induction M generalizing f g with
  | zero => exact fun K => (hf K).mul (hg K)
  | succ M ih =>
      have hf_down : TimeSpatialSmooth M U f := TimeSpatialSmooth.step_down hf
      have hg_down : TimeSpatialSmooth M U g := TimeSpatialSmooth.step_down hg
      obtain ⟨hspf, f_0, hdf, htsf⟩ := hf
      obtain ⟨hspg, g_0, hdg, htsg⟩ := hg
      refine ⟨fun K => (hspf K).mul (hspg K), fun z => f_0 z * g z + f z * g_0 z, ?_,
        (ih htsf hg_down).add (ih hf_down htsg)⟩
      intro z hz
      have h0 : z + (0 : ℝ) • basisE4 0 = z := by simp
      have hm := (hdf z hz).mul (hdg z hz)
      rw [h0] at hm
      exact hm

private lemma TimeSpatialSmooth.inv {M : ℕ} {U : Set SpacetimePt4}
    {f : SpacetimePt4 → ℝ} (hf : TimeSpatialSmooth M U f) (hne : ∀ z ∈ U, f z ≠ 0) :
    TimeSpatialSmooth M U (fun z => (f z)⁻¹) := by
  induction M generalizing f with
  | zero => exact fun K => (hf K).inv hne
  | succ M ih =>
      have hf_down : TimeSpatialSmooth M U f := TimeSpatialSmooth.step_down hf
      obtain ⟨hspf, f_0, hdf, htsf⟩ := hf
      have hinvM : TimeSpatialSmooth M U (fun z => (f z)⁻¹) := ih hf_down hne
      refine ⟨fun K => (hspf K).inv hne,
        fun z => - (f_0 z * ((f z)⁻¹ * (f z)⁻¹)), ?_,
        (htsf.mul (hinvM.mul hinvM)).neg⟩
      intro z hz
      have h0 : z + (0 : ℝ) • basisE4 0 = z := by simp
      have hd_inv := (hdf z hz).inv (by rw [h0]; exact hne z hz)
      rw [h0] at hd_inv
      have halg : -f_0 z / f z ^ 2 = - (f_0 z * ((f z)⁻¹ * (f z)⁻¹)) := by
        field_simp [hne z hz]
      rwa [halg] at hd_inv

private lemma TimeSpatialSmooth.finset_sum {ι : Type*} (S : Finset ι) {M : ℕ} {U : Set SpacetimePt4}
    {f : ι → SpacetimePt4 → ℝ} (hf : ∀ a ∈ S, TimeSpatialSmooth M U (f a)) :
    TimeSpatialSmooth M U (fun z => ∑ a ∈ S, f a z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using TimeSpatialSmooth.const M U 0
  | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- **Spatial-Derivative Invariance of `TimeSpatialSmooth`**:
On any open set `U ⊆ SpacetimePt4`, taking a spatial partial derivative `∂_{i+1} f = g` preserves
`TimeSpatialSmooth M U` at the **same** time-differentiability order `M` (by `clairaut_partials4`)! -/
private lemma TimeSpatialSmooth.spatial_deriv {M : ℕ} {U : Set SpacetimePt4} (hU : IsOpen U)
    {f g : SpacetimePt4 → ℝ} {i : Fin 3}
    (hf : TimeSpatialSmooth M U f)
    (hd : ∀ z ∈ U, HasDerivAt (fun r : ℝ => f (z + r • basisE4 (spatialIdx4 i))) (g z) 0) :
    TimeSpatialSmooth M U g := by
  induction M generalizing f g with
  | zero => exact fun K => (hf (K + 1)).deriv_eq hU hd
  | succ M ih =>
      obtain ⟨hspf, f_0, hdf0, hts0⟩ := hf
      obtain ⟨f_0i, hdf0i, hsf0i⟩ := (hts0.spatial_all 1).2 i
      have hk_cont : ContinuousOn f_0i U := hsf0i
      refine ⟨fun K => (hspf (K + 1)).deriv_eq hU hd, f_0i, ?_, ih hts0 hdf0i⟩
      intro z hz
      exact clairaut_partials4 hU (spatialIdx4 i) hdf0 hd hdf0i hk_cont hz

/-- **`TimeSpatialSmooth M U f ⟹ ContDiffOn ℝ (M : ℕ) f U`**:
Combining `TimeSpatialSmooth.spatial_deriv` with `contDiffOn_succ_of_partials4` upgrades
`TimeSpatialSmooth M U f` to full spacetime `ContDiffOn ℝ (M : ℕ) f U` for every `M : ℕ`! -/
private lemma contDiffOn_of_timeSpatialSmooth {M : ℕ} {U : Set SpacetimePt4} (hU : IsOpen U)
    {f : SpacetimePt4 → ℝ} (hf : TimeSpatialSmooth M U f) :
    ContDiffOn ℝ (M : ℕ) f U := by
  induction M generalizing f with
  | zero => exact contDiffOn_zero.mpr (hf 0)
  | succ M ih =>
      obtain ⟨hspf, f_0, hdf0, hts0⟩ := hf
      choose f_sp hdf_sp _ using fun i : Fin 3 => (hspf 1).2 i
      let g : Fin 4 → SpacetimePt4 → ℝ := fun μ =>
        if hμ : μ = 0 then f_0 else f_sp ⟨μ.val - 1, by omega⟩
      refine contDiffOn_succ_of_partials4 hU (g := g) ?_ ?_
      · intro z hz μ
        dsimp only [g]
        by_cases hμ : μ = 0
        · subst hμ; simp only [↓reduceDIte]; exact hdf0 z hz
        · simp only [hμ, ↓reduceDIte]
          have hsp_eq : spatialIdx4 ⟨μ.val - 1, by omega⟩ = μ := by
            ext; dsimp only [spatialIdx4]; omega
          have hd := hdf_sp ⟨μ.val - 1, by omega⟩ z hz
          rwa [hsp_eq] at hd
      · intro μ
        dsimp only [g]
        by_cases hμ : μ = 0
        · subst hμ; simp only [↓reduceDIte]; exact ih hts0
        · simp only [hμ, ↓reduceDIte]
          have hts_M : TimeSpatialSmooth M U f := TimeSpatialSmooth.step_down ⟨hspf, f_0, hdf0, hts0⟩
          exact ih (hts_M.spatial_deriv hU (hdf_sp ⟨μ.val - 1, by omega⟩))


/-! ### Section 5C.3. Continuum First-Order Reduced Wave Operator, `TimeSpatialSmooth` Closure,
and Subsequential Convergence to an Exact `C^∞` Reduced Einstein Solution -/

/-- Continuum first-order reduced Einstein wave RHS on `SpacetimePt4`. -/
def contWaveRHS (P : SpacetimePt4 → Fin 4 → ℝ) (z : SpacetimePt4)
    (W₀ : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
    (dW_sp : Fin 3 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ) :
    Fin 5 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun c => Matrix.of fun μ ν =>
    - (∑ i : Fin 3, (((redWaveA0 (W₀ 0))⁻¹ * redWaveAk (W₀ 0) i).mulVec
        (fun d => dW_sp i d μ ν)) c) +
    (((redWaveA0 (W₀ 0))⁻¹).mulVec
      (fun d => redWaveNodeSource5 P z W₀ d μ ν)) c

private lemma gridWaveRHS_eq_contWaveRHS (P_box : ℝ) (N : ℕ)
    (P : SpacetimePt4 → Fin 4 → ℝ) (s : ℝ) (w : GridWaveState N) (m : Grid3 N) :
    let h : ℝ := 2 * P_box / (N : ℝ)
    gridWaveRHS P_box N P s w m =
      contWaveRHS P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m)
        (fun i d => Matrix.of fun μ ν => gridCenDiff h i (fun n => w n d μ ν) m) :=
  rfl

private lemma TimeSpatialSmooth.finset_prod {ι : Type*} (S : Finset ι) {M : ℕ} {U : Set SpacetimePt4}
    {f : ι → SpacetimePt4 → ℝ} (hf : ∀ a ∈ S, TimeSpatialSmooth M U (f a)) :
    TimeSpatialSmooth M U (fun z => ∏ a ∈ S, f a z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using TimeSpatialSmooth.const M U 1
  | @insert a S ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).mul
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma TimeSpatialSmooth.matrix_det {d : ℕ} {M : ℕ} {U : Set SpacetimePt4}
    {A : SpacetimePt4 → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j : Fin d, TimeSpatialSmooth M U (fun z => A z i j)) :
    TimeSpatialSmooth M U (fun z => (A z).det) := by
  have hfn : (fun z => (A z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, A z (σ i) i := by
    funext z; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  exact TimeSpatialSmooth.finset_sum Finset.univ fun σ _ =>
    (TimeSpatialSmooth.const M U _).mul
      (TimeSpatialSmooth.finset_prod Finset.univ fun i _ => hA (σ i) i)

private lemma TimeSpatialSmooth.matrix_inv {d : ℕ} {M : ℕ} {U : Set SpacetimePt4}
    {A : SpacetimePt4 → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j : Fin d, TimeSpatialSmooth M U (fun z => A z i j))
    (hdet : ∀ z ∈ U, (A z).det ≠ 0) (ρ σ : Fin d) :
    TimeSpatialSmooth M U (fun z => (A z)⁻¹ ρ σ) := by
  have hfn : (fun z => (A z)⁻¹ ρ σ) =
      fun z => ((A z).det)⁻¹ * ((A z).updateRow σ (Pi.single ρ 1)).det := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      Matrix.adjugate_apply]
  rw [hfn]
  refine ((TimeSpatialSmooth.matrix_det hA).inv hdet).mul
    (TimeSpatialSmooth.matrix_det fun i j => ?_)
  by_cases hi : i = σ
  · have hfn_r : (fun z => (A z).updateRow σ (Pi.single ρ 1) i j) =
        fun _ => (Pi.single ρ (1 : ℝ) : Fin d → ℝ) j := by
      funext z; simp [Matrix.updateRow_apply, hi]
    rw [hfn_r]; exact TimeSpatialSmooth.const M U _
  · have hfn_r : (fun z => (A z).updateRow σ (Pi.single ρ 1) i j) = fun z => A z i j := by
      funext z; simp [Matrix.updateRow_apply, hi]
    rw [hfn_r]; exact hA i j

/-- `TimeSpatialSmooth M U` closure of `contWaveRHS`. -/
private lemma contWaveRHS_timeSpatialSmooth {M : ℕ} {U : Set SpacetimePt4} (hU : IsOpen U)
    {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    {W₀ : SpacetimePt4 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ}
    {dW_sp : Fin 3 → SpacetimePt4 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ}
    (hW₀_sym : ∀ z ∈ U, ∀ c : Fin 5, (W₀ z c).IsSymm)
    (hW₀_near : ∀ z ∈ U, matL1Norm4 (W₀ z 0 - etaMat4) ≤ 1 / 5)
    (hW₀_ts : ∀ (c : Fin 5) (α β : Fin 4), TimeSpatialSmooth M U (fun z => W₀ z c α β))
    (hdW_ts : ∀ (i : Fin 3) (c : Fin 5) (α β : Fin 4),
      TimeSpatialSmooth M U (fun z => dW_sp i z c α β))
    (c : Fin 5) (μ ν : Fin 4) :
    TimeSpatialSmooth M U (fun z => contWaveRHS P z (W₀ z) (fun i => dW_sp i z) c μ ν) := by
  have hnear_sym : ∀ z ∈ U, matL1Norm4 (symPart4 (W₀ z 0) - etaMat4) ≤ 1 / 5 := by
    intro z hz; rw [symPart4_eq_self (hW₀_sym z hz 0)]; exact hW₀_near z hz
  have hG_ts : ∀ a b : Fin 4, TimeSpatialSmooth M U (fun z => symPart4 (W₀ z 0) a b) := by
    intro a b
    have hfn : (fun z => symPart4 (W₀ z 0) a b) =
        fun z => (1 / 2 : ℝ) * (W₀ z 0 a b + W₀ z 0 b a) := by
      funext z; dsimp only [symPart4, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.transpose_apply, smul_eq_mul]
    rw [hfn]
    exact (TimeSpatialSmooth.const M U (1 / 2)).mul ((hW₀_ts 0 a b).add (hW₀_ts 0 b a))
  have hG_det_ne : ∀ z ∈ U, (symPart4 (W₀ z 0)).det ≠ 0 :=
    fun z hz => (near_etaMat4_invertible_and_inv_bound (hnear_sym z hz)).1.ne_zero
  have hGinv_ts : ∀ a b : Fin 4, TimeSpatialSmooth M U (fun z => (symPart4 (W₀ z 0))⁻¹ a b) :=
    fun a b => TimeSpatialSmooth.matrix_inv hG_ts hG_det_ne a b
  have hA0_ts : ∀ a b : Fin 5, TimeSpatialSmooth M U (fun z => redWaveA0 (W₀ z 0) a b) := by
    intro a b
    by_cases h00 : a = 0 ∧ b = 0
    · have hfn : (fun z => redWaveA0 (W₀ z 0) a b) = fun _ => 1 := by
        funext z; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00.1, h00.2]
      rw [hfn]; exact TimeSpatialSmooth.const M U 1
    · by_cases h11 : a = 1 ∧ b = 1
      · have hfn : (fun z => redWaveA0 (W₀ z 0) a b) =
            fun z => - (symPart4 (W₀ z 0))⁻¹ 0 0 := by
          funext z; dsimp only [redWaveA0, Matrix.of_apply]; simp [h11.1, h11.2]
        rw [hfn]; exact (hGinv_ts 0 0).neg
      · by_cases ha2 : 2 ≤ a.val
        · by_cases hb2 : 2 ≤ b.val
          · have hfn : (fun z => redWaveA0 (W₀ z 0) a b) =
                fun z => (symPart4 (W₀ z 0))⁻¹ (spatialIdx4 ⟨a.val - 2, by omega⟩)
                  (spatialIdx4 ⟨b.val - 2, by omega⟩) := by
              funext z; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2, hb2]
            rw [hfn]; exact hGinv_ts _ _
          · have hfn : (fun z => redWaveA0 (W₀ z 0) a b) = fun _ => 0 := by
              funext z; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2, hb2]
            rw [hfn]; exact TimeSpatialSmooth.const M U 0
        · have hfn : (fun z => redWaveA0 (W₀ z 0) a b) = fun _ => 0 := by
            funext z; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2]
          rw [hfn]; exact TimeSpatialSmooth.const M U 0
  have hA0_det_ne : ∀ z ∈ U, (redWaveA0 (W₀ z 0)).det ≠ 0 :=
    fun z hz => (redWaveA0_posDef_and_quad_bounds (hnear_sym z hz)).2.2.ne_zero
  have hA0inv_ts : ∀ a b : Fin 5, TimeSpatialSmooth M U (fun z => (redWaveA0 (W₀ z 0))⁻¹ a b) :=
    fun a b => TimeSpatialSmooth.matrix_inv hA0_ts hA0_det_ne a b
  have hAk_ts : ∀ (i : Fin 3) (a b : Fin 5),
      TimeSpatialSmooth M U (fun z => redWaveAk (W₀ z 0) i a b) := by
    intro i a b
    by_cases h11 : a = 1 ∧ b = 1
    · have hfn : (fun z => redWaveAk (W₀ z 0) i a b) =
          fun z => (-2 : ℝ) * (symPart4 (W₀ z 0))⁻¹ 0 (spatialIdx4 i) := by
        funext z; dsimp only [redWaveAk, Matrix.of_apply]; simp [h11.1, h11.2]
      rw [hfn]; exact (TimeSpatialSmooth.const M U (-2)).mul (hGinv_ts 0 (spatialIdx4 i))
    · by_cases ha1 : a = 1
      · have hb_ne1 : b ≠ 1 := fun hb1 => h11 ⟨ha1, hb1⟩
        by_cases hb2 : 2 ≤ b.val
        · have hfn : (fun z => redWaveAk (W₀ z 0) i a b) =
              fun z => - (symPart4 (W₀ z 0))⁻¹ (spatialIdx4 i)
                (spatialIdx4 ⟨b.val - 2, by omega⟩) := by
            funext z; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb_ne1, hb2]
          rw [hfn]; exact (hGinv_ts _ _).neg
        · have hfn : (fun z => redWaveAk (W₀ z 0) i a b) = fun _ => 0 := by
            funext z; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb_ne1, hb2]
          rw [hfn]; exact TimeSpatialSmooth.const M U 0
      · by_cases hb1 : b = 1
        · by_cases ha2 : 2 ≤ a.val
          · have hfn : (fun z => redWaveAk (W₀ z 0) i a b) =
                fun z => - (symPart4 (W₀ z 0))⁻¹ (spatialIdx4 ⟨a.val - 2, by omega⟩)
                  (spatialIdx4 i) := by
              funext z; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb1, ha2]
            rw [hfn]; exact (hGinv_ts _ _).neg
          · have hfn : (fun z => redWaveAk (W₀ z 0) i a b) = fun _ => 0 := by
              funext z; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb1, ha2]
            rw [hfn]; exact TimeSpatialSmooth.const M U 0
        · have hfn : (fun z => redWaveAk (W₀ z 0) i a b) = fun _ => 0 := by
            funext z; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb1]
          rw [hfn]; exact TimeSpatialSmooth.const M U 0
  have hdG_ts : ∀ (e a b : Fin 4),
      TimeSpatialSmooth M U (fun z => dGFromNode5 (W₀ z) e a b) := by
    intro e a b
    have hfn : (fun z => dGFromNode5 (W₀ z) e a b) =
        fun z => (1 / 2 : ℝ) *
          (W₀ z (if he : e = 0 then 1 else qSlotIdx5 ⟨e.val - 1, by omega⟩) a b +
           W₀ z (if he : e = 0 then 1 else qSlotIdx5 ⟨e.val - 1, by omega⟩) b a) := by
      funext z; dsimp only [dGFromNode5, symPart4, Matrix.of_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
      split_ifs <;> rfl
    rw [hfn]
    exact (TimeSpatialSmooth.const M U (1 / 2)).mul ((hW₀_ts _ a b).add (hW₀_ts _ b a))
  have hP_ts : ∀ lam : Fin 4, TimeSpatialSmooth M U (fun z => P z lam) :=
    fun lam => TimeSpatialSmooth.of_contDiffOn hU M (hP_cd lam).contDiffOn
  have hdP_ts : ∀ (a lam : Fin 4), TimeSpatialSmooth M U (fun z => pderivE4 a (fun q => P q lam) z) :=
    fun a lam => TimeSpatialSmooth.of_contDiffOn hU M
      (contDiffOn_pderivE4_top hU (hP_cd lam).contDiffOn a)
  have hchr_ts : ∀ (σ a b : Fin 4),
      TimeSpatialSmooth M U
        (fun z => algChristoffel4 (symPart4 (W₀ z 0))⁻¹ (dGFromNode5 (W₀ z)) σ a b) := by
    intro σ a b
    dsimp only [algChristoffel4]
    exact (TimeSpatialSmooth.const M U (1 / 2)).mul
      (TimeSpatialSmooth.finset_sum Finset.univ fun ρ _ =>
        (hGinv_ts σ ρ).mul (((hdG_ts a b ρ).add (hdG_ts b a ρ)).sub (hdG_ts ρ a b)))
  have hinvD_ts : ∀ (e ρ σ : Fin 4),
      TimeSpatialSmooth M U
        (fun z => algInvDeriv4 (symPart4 (W₀ z 0))⁻¹ (dGFromNode5 (W₀ z)) e ρ σ) := by
    intro e ρ σ
    dsimp only [algInvDeriv4]
    exact (TimeSpatialSmooth.finset_sum Finset.univ fun τ _ =>
      TimeSpatialSmooth.finset_sum Finset.univ fun κ _ =>
        ((hGinv_ts ρ τ).mul (hdG_ts e τ κ)).mul (hGinv_ts κ σ)).neg
  have hcov_ts : ∀ ν' : Fin 4,
      TimeSpatialSmooth M U
        (fun z => algGaugeCovec4 (symPart4 (W₀ z 0)) (symPart4 (W₀ z 0))⁻¹
          (dGFromNode5 (W₀ z)) (P z) ν') := by
    intro ν'
    dsimp only [algGaugeCovec4]
    exact ((TimeSpatialSmooth.const M U (1 / 2)).mul
      (TimeSpatialSmooth.finset_sum Finset.univ fun a _ =>
        TimeSpatialSmooth.finset_sum Finset.univ fun b _ =>
          (hGinv_ts a b).mul (((hdG_ts a b ν').add (hdG_ts b a ν')).sub (hdG_ts ν' a b)))).sub
      (TimeSpatialSmooth.finset_sum Finset.univ fun lam _ => (hG_ts ν' lam).mul (hP_ts lam))
  have hcovD_ts : ∀ (μ' ν' : Fin 4),
      TimeSpatialSmooth M U
        (fun z => algGaugeCovecDeriv1 (symPart4 (W₀ z 0)) (symPart4 (W₀ z 0))⁻¹
          (dGFromNode5 (W₀ z)) (P z) (fun a lam => pderivE4 a (fun q => P q lam) z) μ' ν') := by
    intro μ' ν'
    dsimp only [algGaugeCovecDeriv1]
    exact ((TimeSpatialSmooth.const M U (1 / 2)).mul
      (TimeSpatialSmooth.finset_sum Finset.univ fun a _ =>
        TimeSpatialSmooth.finset_sum Finset.univ fun b _ =>
          (hinvD_ts μ' a b).mul (((hdG_ts a b ν').add (hdG_ts b a ν')).sub (hdG_ts ν' a b)))).sub
      (TimeSpatialSmooth.finset_sum Finset.univ fun lam _ =>
        ((hdG_ts μ' ν' lam).mul (hP_ts lam)).add ((hG_ts ν' lam).mul (hdP_ts μ' lam)))
  have hchrD_ts : ∀ (c' ρ' a' b' : Fin 4),
      TimeSpatialSmooth M U
        (fun z => algChristoffelDeriv1 (symPart4 (W₀ z 0))⁻¹ (dGFromNode5 (W₀ z)) c' ρ' a' b') :=
    fun c' ρ' a' b' => (TimeSpatialSmooth.const M U (1 / 2)).mul
      (TimeSpatialSmooth.finset_sum Finset.univ fun σ _ =>
        (hinvD_ts c' ρ' σ).mul (((hdG_ts a' b' σ).add (hdG_ts b' a' σ)).sub (hdG_ts σ a' b')))
  have hraw_ts : ∀ (α' β' : Fin 4),
      TimeSpatialSmooth M U
        (fun z => reducedRicciRawLower4 (symPart4 (W₀ z 0)) (symPart4 (W₀ z 0))⁻¹
          (dGFromNode5 (W₀ z)) (P z) (fun a lam => pderivE4 a (fun q => P q lam) z) α' β') := by
    intro α' β'
    dsimp only [reducedRicciRawLower4]
    have ht1 := TimeSpatialSmooth.finset_sum Finset.univ fun μ' _ =>
      (hchrD_ts μ' μ' β' α').sub (hchrD_ts β' μ' μ' α')
    have ht2 := TimeSpatialSmooth.finset_sum Finset.univ fun μ' _ =>
      TimeSpatialSmooth.finset_sum Finset.univ fun lam _ =>
        ((hchr_ts μ' μ' lam).mul (hchr_ts lam β' α')).sub
        ((hchr_ts μ' β' lam).mul (hchr_ts lam μ' α'))
    have ht3a := (TimeSpatialSmooth.const M U (1 / 2)).mul
      ((hcovD_ts α' β').add (hcovD_ts β' α'))
    have ht3b := (TimeSpatialSmooth.const M U (1 / 2)).mul
      (TimeSpatialSmooth.finset_sum Finset.univ fun ρ _ =>
        ((hchr_ts ρ α' β').add (hchr_ts ρ β' α')).mul (hcov_ts ρ))
    exact ((ht1.add ht2).sub ht3a).add ht3b
  have hFsrc_ts : ∀ d : Fin 5,
      TimeSpatialSmooth M U (fun z => redWaveNodeSource5 P z (W₀ z) d μ ν) := by
    intro d
    by_cases hd0 : d = 0
    · have hfn : (fun z => redWaveNodeSource5 P z (W₀ z) d μ ν) =
          fun z => (1 / 2 : ℝ) * (W₀ z 1 μ ν + W₀ z 1 ν μ) := by
        funext z; dsimp only [redWaveNodeSource5, symPart4, Matrix.of_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; simp [hd0]
      rw [hfn]
      exact (TimeSpatialSmooth.const M U (1 / 2)).mul ((hW₀_ts 1 μ ν).add (hW₀_ts 1 ν μ))
    · by_cases hd1 : d = 1
      · have hfn : (fun z => redWaveNodeSource5 P z (W₀ z) d μ ν) =
            fun z => - reducedRicciRawLower4 (symPart4 (W₀ z 0)) (symPart4 (W₀ z 0))⁻¹
              (dGFromNode5 (W₀ z)) (P z) (fun a lam => pderivE4 a (fun q => P q lam) z) μ ν -
              reducedRicciRawLower4 (symPart4 (W₀ z 0)) (symPart4 (W₀ z 0))⁻¹
              (dGFromNode5 (W₀ z)) (P z) (fun a lam => pderivE4 a (fun q => P q lam) z) ν μ := by
          funext z; dsimp only [redWaveNodeSource5, reducedRicciSymLower4, Matrix.of_apply]
          simp [hd1]; ring
        rw [hfn]; exact ((hraw_ts μ ν).neg).sub (hraw_ts ν μ)
      · have hfn : (fun z => redWaveNodeSource5 P z (W₀ z) d μ ν) = fun _ => 0 := by
          funext z; dsimp only [redWaveNodeSource5, Matrix.of_apply]; simp [hd0, hd1]
        rw [hfn]; exact TimeSpatialSmooth.const M U 0
  have hcont_fn : (fun z => contWaveRHS P z (W₀ z) (fun i => dW_sp i z) c μ ν) =
      fun z =>
        - (∑ i : Fin 3, ∑ e : Fin 5, ∑ d : Fin 5,
            ((redWaveA0 (W₀ z 0))⁻¹ c e * redWaveAk (W₀ z 0) i e d) * dW_sp i z d μ ν) +
        (∑ d : Fin 5, (redWaveA0 (W₀ z 0))⁻¹ c d * redWaveNodeSource5 P z (W₀ z) d μ ν) := by
    funext z; dsimp only [contWaveRHS, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hcont_fn]
  exact ((TimeSpatialSmooth.finset_sum Finset.univ fun i _ =>
    TimeSpatialSmooth.finset_sum Finset.univ fun e _ =>
      TimeSpatialSmooth.finset_sum Finset.univ fun d _ =>
        ((hA0inv_ts c e).mul (hAk_ts i e d)).mul (hdW_ts i d μ ν))).neg.add
    (TimeSpatialSmooth.finset_sum Finset.univ fun d _ =>
      (hA0inv_ts c d).mul (hFsrc_ts d))


/-- Continuous algebraic evaluation of `contWaveRHS` on raw numeric tuples, used for uniform
continuity on compact state balls in the `N → ∞` limit. -/
private def algWaveRHSEval (G : Matrix (Fin 4) (Fin 4) ℝ)
    (W₀ : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
    (dW_sp : Fin 3 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
    (P_v : Fin 4 → ℝ) (dP_v : Fin 4 → Fin 4 → ℝ) (c : Fin 5) (μ ν : Fin 4) : ℝ :=
  let A0i := (redWaveA0 G)⁻¹
  let dG := dGFromNode5 W₀
  let F_node : Fin 5 → ℝ := fun d =>
    if d = 0 then symPart4 (W₀ 1) μ ν
    else if d = 1 then
      -2 * reducedRicciSymLower4 (symPart4 G) (symPart4 G)⁻¹ dG P_v dP_v μ ν
    else 0
  let t1 : ℝ := - (∑ i : Fin 3, ((A0i * redWaveAk G i).mulVec (fun d => dW_sp i d μ ν)) c)
  t1 + (A0i.mulVec F_node) c

private lemma algWaveRHSEval_eq_contWaveRHS (P : SpacetimePt4 → Fin 4 → ℝ) (z : SpacetimePt4)
    (W₀ : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
    (dW_sp : Fin 3 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 5) (μ ν : Fin 4) :
    algWaveRHSEval (W₀ 0) W₀ dW_sp (P z) (fun a lam => pderivE4 a (fun q => P q lam) z) c μ ν =
      contWaveRHS P z W₀ dW_sp c μ ν := by
  rfl

/-- Helper 1 for RHS convergence: uniform mesh-independent bound on first forward differences
`Δ_i (gridWaveRHS ...)` whenever `‖w‖_{W^{3, ∞}_h} ≤ B_sup`. -/
private lemma exists_gridWaveRHS_fwdDiff_bound {P_box : ℝ} (hP_box : 0 < P_box)
    {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    (hP_per : ∀ (z : SpacetimePt4) (i : Fin 3) (lam : Fin 4),
      P (z + (2 * P_box) • basisE4 (spatialIdx4 i)) lam = P z lam)
    (T_max : ℝ) {B_sup : ℝ} (hB_pos : 0 < B_sup) :
    ∃ C_rhs_d1 : ℝ, 0 ≤ C_rhs_d1 ∧
      ∀ (N : ℕ) [NeZero N], ∀ s ∈ Icc (-T_max) T_max, ∀ w : GridWaveState N,
        (∀ m c, (w m c).IsSymm) →
        (∀ m, matL1Norm4 (w m 0 - etaMat4) ≤ 1 / 5) →
        gridWaveStateSupSum (2 * P_box / (N : ℝ)) 3 w ≤ B_sup →
        ∀ (i : Fin 3) (c₀ : Fin 5) (μ₀ ν₀ : Fin 4),
          gridSupNorm (gridFwdDiff (2 * P_box / (N : ℝ)) i
            (fun m => gridWaveRHS P_box N P s w m c₀ μ₀ ν₀)) ≤ C_rhs_d1 := by
  obtain ⟨C_cf, hCcf_nn, hcf_all⟩ := exists_tame_redWave_coeffs hP_box hP_cd hP_per T_max 1 B_sup
  let M1_card : ℝ := ((multiIndicesUpTo3 1).card : ℝ)
  let C_rhs_d1 : ℝ := 15 * (M1_card * 2 * C_cf * B_sup) + C_cf
  refine ⟨C_rhs_d1, by dsimp only [C_rhs_d1, M1_card]; positivity, ?_⟩
  intro N _ s hs w hw_sym hw_near hw_sup3 i c₀ μ₀ ν₀
  let h := 2 * P_box / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos N))
  have hsup1 : gridWaveStateSupSum h (max 1 ((1 + 1) / 2)) w ≤ B_sup := by
    have hle : max 1 ((1 + 1) / 2) ≤ 3 := by decide
    refine le_trans (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun α _ =>
      Finset.sum_le_sum fun β _ => gridDiffSupNorm_mono h hle _) hw_sup3
  obtain ⟨_, hB_t, hFt_t⟩ := hcf_all N s hs w hw_sym hw_near hsup1
  have hmem1 : [i] ∈ multiIndicesUpTo3 1 := mem_multiIndicesUpTo3_iff.mpr (by simp)
  have hcen_d1 : ∀ (j : Fin 3) (d : Fin 5),
      gridDiffSupNorm h 1 (gridCenDiff h j (fun m => w m d μ₀ ν₀)) ≤ B_sup := by
    intro j d
    have hw2 : gridDiffSupNorm h 2 (fun m => w m d μ₀ ν₀) ≤ B_sup :=
      le_trans (gridDiffSupNorm_mono h (by decide : 2 ≤ 3) _)
        (le_trans
          (le_trans (Finset.single_le_sum (f := fun r => gridDiffSupNorm h 3 (fun m => w m d μ₀ r))
            (fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ ν₀))
            (le_trans (Finset.single_le_sum (f := fun q => ∑ r, gridDiffSupNorm h 3 (fun m => w m d q r))
              (fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ μ₀))
              (Finset.single_le_sum (f := fun p => ∑ q, ∑ r, gridDiffSupNorm h 3 (fun m => w m p q r))
                (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _)
                (Finset.mem_univ d))))
          hw_sup3)
    exact le_trans (gridDiffSupNorm_cenDiff_le hh_pos.le 1 j _) hw2
  let B_op : Fin 3 → Fin 5 → Grid3 N → ℝ :=
    fun j d m => ((redWaveA0 (w m 0))⁻¹ * redWaveAk (w m 0) j) c₀ d
  let F_op : Grid3 N → ℝ := fun m =>
    ((redWaveA0 (w m 0))⁻¹.mulVec
      (fun d => redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 P_box N m)) (w m) d μ₀ ν₀)) c₀
  have hB_d1 : ∀ j d, gridDiffSupNorm h 1 (B_op j d) ≤ C_cf := fun j d => (hB_t j c₀ d).sup_le
  have hF_d1 : gridSupNorm (gridFwdDiff h i F_op) ≤ C_cf :=
    le_trans (Finset.single_le_sum (f := fun α => gridSupNorm (gridIterFwdDiff h α F_op))
      (fun _ _ => gridSupNorm_nonneg _) hmem1) (hFt_t c₀ μ₀ ν₀).sup_le
  refine gridSupNorm_le_iff.mpr fun m => ?_
  have hrhs_fn : (fun n' => gridWaveRHS P_box N P s w n' c₀ μ₀ ν₀) =
      fun n' => - (∑ j : Fin 3, ∑ d : Fin 5, B_op j d n' * gridCenDiff h j (fun q => w q d μ₀ ν₀) n') + F_op n' :=
    funext fun _ => rfl
  have hd_split : gridIterFwdDiff h [i] (fun n' => gridWaveRHS P_box N P s w n' c₀ μ₀ ν₀) m =
      - (∑ j : Fin 3, ∑ d : Fin 5, gridIterFwdDiff h [i] (fun n' => B_op j d n' * gridCenDiff h j (fun q => w q d μ₀ ν₀) n') m) +
      gridIterFwdDiff h [i] F_op m := by
    rw [hrhs_fn, congrFun (gridIterFwdDiff_add h [i] _ _) m,
      congrFun (gridIterFwdDiff_neg h [i] _) m,
      congrFun (gridIterFwdDiff_finset_sum Finset.univ h [i] _) m]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => congrFun (gridIterFwdDiff_finset_sum Finset.univ h [i] _) m
  change |gridIterFwdDiff h [i] (fun n' => gridWaveRHS P_box N P s w n' c₀ μ₀ ν₀) m| ≤ C_rhs_d1
  rw [hd_split]
  have hprod_bd : ∀ (j : Fin 3) (d : Fin 5),
      |gridIterFwdDiff h [i] (fun n' => B_op j d n' * gridCenDiff h j (fun q => w q d μ₀ ν₀) n') m| ≤
      M1_card * 2 * C_cf * B_sup := by
    intro j d
    have hp := gridDiffSupNorm_mul_le hh_pos.ne' 1 (B_op j d) (gridCenDiff h j (fun q => w q d μ₀ ν₀))
    rw [pow_one] at hp
    have h1 := le_trans (abs_le_gridSupNorm _ m)
      (Finset.single_le_sum (f := fun α => gridSupNorm (gridIterFwdDiff h α
          (fun n' => B_op j d n' * gridCenDiff h j (fun q => w q d μ₀ ν₀) n')))
        (fun _ _ => gridSupNorm_nonneg _) hmem1)
    have hm := mul_le_mul (hB_d1 j d) (hcen_d1 j d) (gridDiffSupNorm_nonneg _ _ _) hCcf_nn
    have hm2 := mul_le_mul_of_nonneg_left hm (by dsimp only [M1_card]; positivity : 0 ≤ M1_card * 2)
    have hr : (M1_card * 2) * (C_cf * B_sup) = M1_card * 2 * C_cf * B_sup := by ring
    rw [hr] at hm2
    have hpa : ((multiIndicesUpTo3 1).card : ℝ) * 2 * gridDiffSupNorm h 1 (B_op j d) *
        gridDiffSupNorm h 1 (gridCenDiff h j (fun q => w q d μ₀ ν₀)) =
        (M1_card * 2) * (gridDiffSupNorm h 1 (B_op j d) *
          gridDiffSupNorm h 1 (gridCenDiff h j (fun q => w q d μ₀ ν₀))) := by
      dsimp only [M1_card]; ring
    rw [hpa] at hp
    exact le_trans h1 (le_trans hp hm2)
  have htri1 := abs_add_le
    (- ∑ j : Fin 3, ∑ d : Fin 5, gridIterFwdDiff h [i] (fun n' => B_op j d n' * gridCenDiff h j (fun q => w q d μ₀ ν₀) n') m)
    (gridIterFwdDiff h [i] F_op m)
  rw [abs_neg] at htri1
  have hsum_bd : |∑ j : Fin 3, ∑ d : Fin 5, gridIterFwdDiff h [i]
      (fun n' => B_op j d n' * gridCenDiff h j (fun q => w q d μ₀ ν₀) n') m| ≤
      15 * (M1_card * 2 * C_cf * B_sup) := by
    calc |∑ j : Fin 3, ∑ d : Fin 5, _|
        ≤ ∑ j : Fin 3, ∑ d : Fin 5, |gridIterFwdDiff h [i] _ m| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _j : Fin 3, ∑ _d : Fin 5, (M1_card * 2 * C_cf * B_sup) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun d _ => hprod_bd j d
      _ = 15 * (M1_card * 2 * C_cf * B_sup) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hf_m : |gridIterFwdDiff h [i] F_op m| ≤ C_cf := le_trans (abs_le_gridSupNorm (gridFwdDiff h i F_op) m) hF_d1
  dsimp only [C_rhs_d1]
  linarith [htri1, hsum_bd, hf_m]

/-- Helper 2 for RHS convergence: uniform continuity of `algWaveRHSEval` on the compact
near-Minkowski state ball of radius `R_big > 0`. -/
private abbrev WaveEvalTuple : Type :=
  (Fin 5 → Fin 4 → Fin 4 → ℝ) ×
  (Fin 3 → Fin 5 → Fin 4 → Fin 4 → ℝ) ×
  (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

private def waveEvalBall (R_big : ℝ) : Set WaveEvalTuple :=
  {X : WaveEvalTuple |
    matL1Norm4 (symPart4 (Matrix.of (X.1 0)) - etaMat4) ≤ 1 / 5 ∧
    (∀ c α β, |X.1 c α β| ≤ R_big) ∧
    (∀ i c α β, |X.2.1 i c α β| ≤ R_big) ∧
    (∀ lam, |X.2.2.1 lam| ≤ R_big) ∧
    (∀ a lam, |X.2.2.2 a lam| ≤ R_big)}

private lemma exists_algWaveRHSEval_uniform_cont {R_big : ℝ} (hR_pos : 0 < R_big)
    (c₀ : Fin 5) (μ₀ ν₀ : Fin 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_uc > 0, ∀ X ∈ waveEvalBall R_big, ∀ Y ∈ waveEvalBall R_big,
      (∀ c α β, |X.1 c α β - Y.1 c α β| < δ_uc) →
      (∀ i c α β, |X.2.1 i c α β - Y.2.1 i c α β| < δ_uc) →
      (∀ lam, |X.2.2.1 lam - Y.2.2.1 lam| < δ_uc) →
      (∀ a lam, |X.2.2.2 a lam - Y.2.2.2 a lam| < δ_uc) →
      |algWaveRHSEval (Matrix.of (X.1 0)) (fun c => Matrix.of (X.1 c))
          (fun i c => Matrix.of (X.2.1 i c)) X.2.2.1 X.2.2.2 c₀ μ₀ ν₀ -
        algWaveRHSEval (Matrix.of (Y.1 0)) (fun c => Matrix.of (Y.1 c))
          (fun i c => Matrix.of (Y.2.1 i c)) Y.2.2.1 Y.2.2.2 c₀ μ₀ ν₀| < ε := by
  let K_st := waveEvalBall R_big
  have hp1 : ∀ c α β, Continuous (fun X : WaveEvalTuple => X.1 c α β) := fun c α β =>
    continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_pi_iff.mp continuous_fst c) α) β
  have hp2 : ∀ i c α β, Continuous (fun X : WaveEvalTuple => X.2.1 i c α β) := fun i c α β =>
    continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_pi_iff.mp
      (continuous_pi_iff.mp (continuous_fst.comp continuous_snd) i) c) α) β
  have hp3 : ∀ lam, Continuous (fun X : WaveEvalTuple => X.2.2.1 lam) := fun lam =>
    continuous_pi_iff.mp (continuous_fst.comp (continuous_snd.comp continuous_snd)) lam
  have hp4 : ∀ a lam, Continuous (fun X : WaveEvalTuple => X.2.2.2 a lam) := fun a lam =>
    continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_snd.comp (continuous_snd.comp continuous_snd)) a) lam
  have hK_closed : IsClosed K_st := by
    have hc1 : Continuous (fun X : WaveEvalTuple => matL1Norm4 (symPart4 (Matrix.of (X.1 0)) - etaMat4)) := by
      dsimp only [matL1Norm4, symPart4]
      refine continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ => ?_
      simp only [Matrix.sub_apply, Matrix.of_apply]
      exact ((continuous_const.mul ((hp1 0 α β).add (hp1 0 β α))).sub continuous_const).abs
    have hK_eq : K_st =
        {X : WaveEvalTuple | matL1Norm4 (symPart4 (Matrix.of (X.1 0)) - etaMat4) ≤ 1 / 5} ∩
        (⋂ (c : Fin 5) (α : Fin 4) (β : Fin 4), {X : WaveEvalTuple | |X.1 c α β| ≤ R_big}) ∩
        (⋂ (i : Fin 3) (c : Fin 5) (α : Fin 4) (β : Fin 4),
          {X : WaveEvalTuple | |X.2.1 i c α β| ≤ R_big}) ∩
        (⋂ (lam : Fin 4), {X : WaveEvalTuple | |X.2.2.1 lam| ≤ R_big}) ∩
        (⋂ (a : Fin 4) (lam : Fin 4), {X : WaveEvalTuple | |X.2.2.2 a lam| ≤ R_big}) := by
      ext X; simp [K_st, waveEvalBall, and_assoc]
    rw [hK_eq]
    exact ((((isClosed_le hc1 continuous_const).inter
      (isClosed_iInter fun c => isClosed_iInter fun α => isClosed_iInter fun β =>
        isClosed_le (hp1 c α β).abs continuous_const)).inter
      (isClosed_iInter fun i => isClosed_iInter fun c => isClosed_iInter fun α =>
        isClosed_iInter fun β => isClosed_le (hp2 i c α β).abs continuous_const)).inter
      (isClosed_iInter fun lam => isClosed_le (hp3 lam).abs continuous_const)).inter
      (isClosed_iInter fun a => isClosed_iInter fun lam =>
        isClosed_le (hp4 a lam).abs continuous_const)
  have hK_cpt : IsCompact K_st := by
    refine Metric.isCompact_of_isClosed_isBounded hK_closed ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : WaveEvalTuple)]
    refine ⟨R_big, fun X hX => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · exact (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun c =>
        (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun α =>
          (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun β => by
            rw [Real.norm_eq_abs]; exact hX.2.1 c α β
    · exact (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun i =>
        (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun c =>
          (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun α =>
            (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun β => by
              rw [Real.norm_eq_abs]; exact hX.2.2.1 i c α β
    · exact (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun lam => by
        rw [Real.norm_eq_abs]; exact hX.2.2.2.1 lam
    · exact (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun a =>
        (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun lam => by
          rw [Real.norm_eq_abs]; exact hX.2.2.2.2 a lam
  let evalF : WaveEvalTuple → ℝ := fun X =>
    algWaveRHSEval (Matrix.of (X.1 0)) (fun c => Matrix.of (X.1 c))
      (fun i c => Matrix.of (X.2.1 i c)) X.2.2.1 X.2.2.2 c₀ μ₀ ν₀
  have heval_cont : ContinuousOn evalF K_st := by
    have hdet_c : ∀ {d : ℕ} (M_fn : WaveEvalTuple → Matrix (Fin d) (Fin d) ℝ),
        (∀ i j, ContinuousOn (fun X => M_fn X i j) K_st) →
        ContinuousOn (fun X => (M_fn X).det) K_st := by
      intro d M_fn hM
      have hfn : (fun X => (M_fn X).det) =
          fun X => ∑ σ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, M_fn X (σ i) i := by
        funext X; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hfn]
      refine continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul ?_
      have hpr : ∀ S : Finset (Fin d), ContinuousOn (fun X => ∏ i ∈ S, M_fn X (σ i) i) K_st := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | @insert i S hi ih => simp_rw [Finset.prod_insert hi]; exact (hM _ _).mul ih
      exact hpr Finset.univ
    have hinv_c : ∀ {d : ℕ} (M_fn : WaveEvalTuple → Matrix (Fin d) (Fin d) ℝ),
        (∀ i j, ContinuousOn (fun X => M_fn X i j) K_st) →
        (∀ X ∈ K_st, (M_fn X).det ≠ 0) →
        ∀ p q : Fin d, ContinuousOn (fun X => (M_fn X)⁻¹ p q) K_st := by
      intro d M_fn hM hne p q
      have hfn : (fun X => (M_fn X)⁻¹ p q) =
          fun X => ((M_fn X).det)⁻¹ * ((M_fn X).updateRow q (Pi.single p 1)).det := by
        funext X
        rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
          Matrix.adjugate_apply]
      rw [hfn]
      refine ((hdet_c M_fn hM).inv₀ hne).mul (hdet_c _ fun i j => ?_)
      by_cases hi : i = q
      · have hr : (fun X => (M_fn X).updateRow q (Pi.single p 1) i j) =
            fun _ => (Pi.single p (1 : ℝ) : Fin d → ℝ) j := by
          funext X; simp [Matrix.updateRow_apply, hi]
        rw [hr]; exact continuousOn_const
      · have hr : (fun X => (M_fn X).updateRow q (Pi.single p 1) i j) = fun X => M_fn X i j := by
          funext X; simp [Matrix.updateRow_apply, hi]
        rw [hr]; exact hM i j
    have hX1 : ∀ c α β, ContinuousOn (fun X : WaveEvalTuple => X.1 c α β) K_st :=
      fun c α β => ((continuous_apply β).comp ((continuous_apply α).comp
        ((continuous_apply c).comp continuous_fst))).continuousOn
    have hX2 : ∀ i c α β, ContinuousOn (fun X : WaveEvalTuple => X.2.1 i c α β) K_st :=
      fun i c α β => ((continuous_apply β).comp ((continuous_apply α).comp
        ((continuous_apply c).comp ((continuous_apply i).comp
          (continuous_fst.comp continuous_snd))))).continuousOn
    have hX3 : ∀ lam, ContinuousOn (fun X : WaveEvalTuple => X.2.2.1 lam) K_st :=
      fun lam => ((continuous_apply lam).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn
    have hX4 : ∀ a lam, ContinuousOn (fun X : WaveEvalTuple => X.2.2.2 a lam) K_st :=
      fun a lam => ((continuous_apply lam).comp ((continuous_apply a).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn
    have hG_c : ∀ a b, ContinuousOn (fun X : WaveEvalTuple => symPart4 (Matrix.of (X.1 0)) a b) K_st :=
      fun a b => continuousOn_const.mul ((hX1 0 a b).add (hX1 0 b a))
    have hGi_c : ∀ a b, ContinuousOn (fun X : WaveEvalTuple => (symPart4 (Matrix.of (X.1 0)))⁻¹ a b) K_st :=
      hinv_c _ hG_c fun X hX => (near_etaMat4_invertible_and_inv_bound hX.1).1.ne_zero
    have hA0_c : ∀ a b, ContinuousOn (fun X : WaveEvalTuple => redWaveA0 (Matrix.of (X.1 0)) a b) K_st := by
      intro a b
      by_cases h00 : a = 0 ∧ b = 0
      · have hfn : (fun X : WaveEvalTuple => redWaveA0 (Matrix.of (X.1 0)) a b) = fun _ => 1 := by
          funext X; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00.1, h00.2]
        rw [hfn]; exact continuousOn_const
      · by_cases h11 : a = 1 ∧ b = 1
        · have hfn : (fun X : WaveEvalTuple => redWaveA0 (Matrix.of (X.1 0)) a b) =
              fun X => - (symPart4 (Matrix.of (X.1 0)))⁻¹ 0 0 := by
            funext X; dsimp only [redWaveA0, Matrix.of_apply]; simp [h11.1, h11.2]
          rw [hfn]; exact (hGi_c 0 0).neg
        · by_cases ha2 : 2 ≤ a.val
          · by_cases hb2 : 2 ≤ b.val
            · have hfn : (fun X : WaveEvalTuple => redWaveA0 (Matrix.of (X.1 0)) a b) =
                  fun X => (symPart4 (Matrix.of (X.1 0)))⁻¹ (spatialIdx4 ⟨a.val - 2, by omega⟩)
                    (spatialIdx4 ⟨b.val - 2, by omega⟩) := by
                funext X; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2, hb2]
              rw [hfn]; exact hGi_c _ _
            · have hfn : (fun X : WaveEvalTuple => redWaveA0 (Matrix.of (X.1 0)) a b) = fun _ => 0 := by
                funext X; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2, hb2]
              rw [hfn]; exact continuousOn_const
          · have hfn : (fun X : WaveEvalTuple => redWaveA0 (Matrix.of (X.1 0)) a b) = fun _ => 0 := by
              funext X; dsimp only [redWaveA0, Matrix.of_apply]; simp [h00, h11, ha2]
            rw [hfn]; exact continuousOn_const
    have hA0i_c : ∀ a b, ContinuousOn (fun X : WaveEvalTuple => (redWaveA0 (Matrix.of (X.1 0)))⁻¹ a b) K_st :=
      hinv_c _ hA0_c fun X hX => (redWaveA0_posDef_and_quad_bounds hX.1).2.2.ne_zero
    have hAk_c : ∀ i a b, ContinuousOn (fun X : WaveEvalTuple => redWaveAk (Matrix.of (X.1 0)) i a b) K_st := by
      intro i a b
      by_cases h11 : a = 1 ∧ b = 1
      · have hfn : (fun X : WaveEvalTuple => redWaveAk (Matrix.of (X.1 0)) i a b) =
            fun X => (-2 : ℝ) * (symPart4 (Matrix.of (X.1 0)))⁻¹ 0 (spatialIdx4 i) := by
          funext X; dsimp only [redWaveAk, Matrix.of_apply]; simp [h11.1, h11.2]
        rw [hfn]; exact continuousOn_const.mul (hGi_c 0 (spatialIdx4 i))
      · by_cases ha1 : a = 1
        · have hb_ne1 : b ≠ 1 := fun hb1 => h11 ⟨ha1, hb1⟩
          by_cases hb2 : 2 ≤ b.val
          · have hfn : (fun X : WaveEvalTuple => redWaveAk (Matrix.of (X.1 0)) i a b) =
                fun X => - (symPart4 (Matrix.of (X.1 0)))⁻¹ (spatialIdx4 i)
                  (spatialIdx4 ⟨b.val - 2, by omega⟩) := by
              funext X; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb_ne1, hb2]
            rw [hfn]; exact (hGi_c _ _).neg
          · have hfn : (fun X : WaveEvalTuple => redWaveAk (Matrix.of (X.1 0)) i a b) = fun _ => 0 := by
              funext X; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb_ne1, hb2]
            rw [hfn]; exact continuousOn_const
        · by_cases hb1 : b = 1
          · by_cases ha2 : 2 ≤ a.val
            · have hfn : (fun X : WaveEvalTuple => redWaveAk (Matrix.of (X.1 0)) i a b) =
                  fun X => - (symPart4 (Matrix.of (X.1 0)))⁻¹ (spatialIdx4 ⟨a.val - 2, by omega⟩)
                    (spatialIdx4 i) := by
                funext X; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb1, ha2]
              rw [hfn]; exact (hGi_c _ _).neg
            · have hfn : (fun X : WaveEvalTuple => redWaveAk (Matrix.of (X.1 0)) i a b) = fun _ => 0 := by
                funext X; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb1, ha2]
              rw [hfn]; exact continuousOn_const
          · have hfn : (fun X : WaveEvalTuple => redWaveAk (Matrix.of (X.1 0)) i a b) = fun _ => 0 := by
              funext X; dsimp only [redWaveAk, Matrix.of_apply]; simp [ha1, hb1]
            rw [hfn]; exact continuousOn_const
    have hdG_c : ∀ e p q, ContinuousOn (fun X : WaveEvalTuple => dGFromNode5 (fun c => Matrix.of (X.1 c)) e p q) K_st := by
      intro e p q
      have hfn : (fun X : WaveEvalTuple => dGFromNode5 (fun c => Matrix.of (X.1 c)) e p q) =
          fun X => (1 / 2 : ℝ) *
            (X.1 (if he : e = 0 then 1 else qSlotIdx5 ⟨e.val - 1, by omega⟩) p q +
             X.1 (if he : e = 0 then 1 else qSlotIdx5 ⟨e.val - 1, by omega⟩) q p) := by
        funext X; dsimp only [dGFromNode5, symPart4, Matrix.of_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; split_ifs <;> rfl
      rw [hfn]; exact continuousOn_const.mul ((hX1 _ p q).add (hX1 _ q p))
    have hchr : ∀ σ a b, ContinuousOn (fun X : WaveEvalTuple =>
        algChristoffel4 (symPart4 (Matrix.of (X.1 0)))⁻¹ (dGFromNode5 (fun c => Matrix.of (X.1 c))) σ a b) K_st :=
      fun σ a b => continuousOn_const.mul (continuousOn_finsetSum _ fun ρ _ =>
        (hGi_c σ ρ).mul (((hdG_c a b ρ).add (hdG_c b a ρ)).sub (hdG_c ρ a b)))
    have hiD : ∀ e ρ σ, ContinuousOn (fun X : WaveEvalTuple =>
        algInvDeriv4 (symPart4 (Matrix.of (X.1 0)))⁻¹ (dGFromNode5 (fun c => Matrix.of (X.1 c))) e ρ σ) K_st :=
      fun e ρ σ => (continuousOn_finsetSum _ fun τ _ => continuousOn_finsetSum _ fun κ _ =>
        ((hGi_c ρ τ).mul (hdG_c e τ κ)).mul (hGi_c κ σ)).neg
    have hcv : ∀ ν', ContinuousOn (fun X : WaveEvalTuple =>
        algGaugeCovec4 (symPart4 (Matrix.of (X.1 0))) (symPart4 (Matrix.of (X.1 0)))⁻¹
          (dGFromNode5 (fun c => Matrix.of (X.1 c))) X.2.2.1 ν') K_st :=
      fun ν' => (continuousOn_const.mul (continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun b _ => (hGi_c a b).mul
          (((hdG_c a b ν').add (hdG_c b a ν')).sub (hdG_c ν' a b)))).sub
        (continuousOn_finsetSum _ fun lam _ => (hG_c ν' lam).mul (hX3 lam))
    have hcvD : ∀ μ' ν', ContinuousOn (fun X : WaveEvalTuple =>
        algGaugeCovecDeriv1 (symPart4 (Matrix.of (X.1 0))) (symPart4 (Matrix.of (X.1 0)))⁻¹
          (dGFromNode5 (fun c => Matrix.of (X.1 c))) X.2.2.1 X.2.2.2 μ' ν') K_st :=
      fun μ' ν' => (continuousOn_const.mul (continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun b _ => (hiD μ' a b).mul
          (((hdG_c a b ν').add (hdG_c b a ν')).sub (hdG_c ν' a b)))).sub
        (continuousOn_finsetSum _ fun lam _ =>
          ((hdG_c μ' ν' lam).mul (hX3 lam)).add ((hG_c ν' lam).mul (hX4 μ' lam)))
    have hchrD : ∀ c' ρ' a' b', ContinuousOn (fun X : WaveEvalTuple =>
        algChristoffelDeriv1 (symPart4 (Matrix.of (X.1 0)))⁻¹
          (dGFromNode5 (fun c => Matrix.of (X.1 c))) c' ρ' a' b') K_st :=
      fun c' ρ' a' b' => continuousOn_const.mul (continuousOn_finsetSum _ fun σ _ =>
        (hiD c' ρ' σ).mul (((hdG_c a' b' σ).add (hdG_c b' a' σ)).sub (hdG_c σ a' b')))
    have hraw_c : ∀ p q, ContinuousOn (fun X : WaveEvalTuple =>
        reducedRicciRawLower4 (symPart4 (Matrix.of (X.1 0))) (symPart4 (Matrix.of (X.1 0)))⁻¹
          (dGFromNode5 (fun c => Matrix.of (X.1 c))) X.2.2.1 X.2.2.2 p q) K_st :=
      fun p q => (((continuousOn_finsetSum _ fun μ' _ =>
        (hchrD μ' μ' q p).sub (hchrD q μ' μ' p)).add
        (continuousOn_finsetSum _ fun μ' _ => continuousOn_finsetSum _ fun lam _ =>
          ((hchr μ' μ' lam).mul (hchr lam q p)).sub ((hchr μ' q lam).mul (hchr lam μ' p)))).sub
        (continuousOn_const.mul ((hcvD p q).add (hcvD q p)))).add
        (continuousOn_const.mul (continuousOn_finsetSum _ fun ρ _ =>
          ((hchr ρ p q).add (hchr ρ q p)).mul (hcv ρ)))
    have hF_c : ∀ d : Fin 5, ContinuousOn (fun X : WaveEvalTuple =>
        if d = 0 then symPart4 (Matrix.of (X.1 1)) μ₀ ν₀
        else if d = 1 then
          -2 * reducedRicciSymLower4 (symPart4 (Matrix.of (X.1 0))) (symPart4 (Matrix.of (X.1 0)))⁻¹
            (dGFromNode5 (fun c => Matrix.of (X.1 c))) X.2.2.1 X.2.2.2 μ₀ ν₀
        else (0 : ℝ)) K_st := by
      intro d
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte]; exact continuousOn_const.mul ((hX1 1 μ₀ ν₀).add (hX1 1 ν₀ μ₀))
      · by_cases hd1 : d = 1
        · simp only [hd1, ↓reduceIte]; dsimp only [reducedRicciSymLower4]
          exact continuousOn_const.mul (continuousOn_const.mul ((hraw_c μ₀ ν₀).add (hraw_c ν₀ μ₀)))
        · simp only [hd0, hd1, ↓reduceIte]; exact continuousOn_const
    have hfn_ev : evalF = fun X =>
        - (∑ i : Fin 3, ∑ e : Fin 5, ∑ d : Fin 5,
            ((redWaveA0 (Matrix.of (X.1 0)))⁻¹ c₀ e * redWaveAk (Matrix.of (X.1 0)) i e d) *
              X.2.1 i d μ₀ ν₀) +
        ∑ d : Fin 5, (redWaveA0 (Matrix.of (X.1 0)))⁻¹ c₀ d *
          (if d = 0 then symPart4 (Matrix.of (X.1 1)) μ₀ ν₀
           else if d = 1 then
             -2 * reducedRicciSymLower4 (symPart4 (Matrix.of (X.1 0))) (symPart4 (Matrix.of (X.1 0)))⁻¹
               (dGFromNode5 (fun c => Matrix.of (X.1 c))) X.2.2.1 X.2.2.2 μ₀ ν₀
           else 0) := by
      funext X; dsimp only [evalF, algWaveRHSEval, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.of_apply]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [hfn_ev]
    exact ((continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun e _ =>
      continuousOn_finsetSum _ fun d _ => ((hA0i_c c₀ e).mul (hAk_c i e d)).mul (hX2 i d μ₀ ν₀))).neg.add
      (continuousOn_finsetSum _ fun d _ => (hA0i_c c₀ d).mul (hF_c d))
  obtain ⟨δ_uc, hδuc_pos, hδuc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK_cpt.uniformContinuousOn_of_continuous heval_cont) ε hε
  refine ⟨δ_uc, hδuc_pos, fun X hX Y hY h1 h2 h3 h4 => ?_⟩
  have hdist : dist X Y < δ_uc := by
    rw [dist_eq_norm, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    refine max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))
    · exact (pi_norm_lt_iff hδuc_pos).mpr fun c => (pi_norm_lt_iff hδuc_pos).mpr fun α =>
        (pi_norm_lt_iff hδuc_pos).mpr fun β => by simpa [Real.norm_eq_abs] using h1 c α β
    · exact (pi_norm_lt_iff hδuc_pos).mpr fun i => (pi_norm_lt_iff hδuc_pos).mpr fun c =>
        (pi_norm_lt_iff hδuc_pos).mpr fun α => (pi_norm_lt_iff hδuc_pos).mpr fun β => by
          simpa [Real.norm_eq_abs] using h2 i c α β
    · exact (pi_norm_lt_iff hδuc_pos).mpr fun lam => by simpa [Real.norm_eq_abs] using h3 lam
    · exact (pi_norm_lt_iff hδuc_pos).mpr fun a => (pi_norm_lt_iff hδuc_pos).mpr fun lam => by
        simpa [Real.norm_eq_abs] using h4 a lam
  have h := hδuc X hX Y hY hdist
  rwa [Real.dist_eq] at h


/-- Smooth periodic spacetime field on `[-T, T] × ℝ³` is globally bounded and globally spatially
Lipschitz in `x : Vec3` uniformly over `s ∈ [-T, T]`. -/
private lemma exists_periodic_spacetime_bound_and_xlip {P_box : ℝ} (hP_box : 0 < P_box)
    (T : ℝ) {F : SpacetimePt4 → ℝ}
    (hF_cd : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_per : ∀ (z : SpacetimePt4) (k : Fin 3),
      F (z + (2 * P_box) • basisE4 (spatialIdx4 k)) = F z) :
    ∃ (B_F L_F : ℝ), 0 ≤ B_F ∧ 0 ≤ L_F ∧
      (∀ s ∈ Icc (-T) T, ∀ x : Vec3, |F (mkSpacetimePt4 s x)| ≤ B_F) ∧
      (∀ s ∈ Icc (-T) T, ∀ x y : Vec3,
        |F (mkSpacetimePt4 s y) - F (mkSpacetimePt4 s x)| ≤ L_F * ‖y - x‖) := by
  let φ_emb : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 p.1 p.2
  have hφ_cont : Continuous φ_emb := by
    dsimp only [φ_emb, mkSpacetimePt4]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun μ => ?_)
    by_cases hμ : μ = 0
    · subst hμ; simp only [↓reduceDIte]; exact continuous_fst
    · simp only [hμ, ↓reduceDIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨μ.val - 1, by omega⟩ : Fin 3)).continuous.comp
        continuous_snd
  let K_box : Set (ℝ × Vec3) := Icc (- max 0 T) (max 0 T) ×ˢ Metric.closedBall (0 : Vec3) (3 * P_box)
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsh_eq : ∀ (s : ℝ) (v : Vec3) (k : Fin 3),
      mkSpacetimePt4 s (v + (2 * P_box) • basisVec3 k) =
        mkSpacetimePt4 s v + (2 * P_box) • basisE4 (spatialIdx4 k) :=
    fun s v k => mkSpacetimePt4_add_smul_spatial s (2 * P_box) v k
  obtain ⟨B₀, hB₀⟩ := hK_cpt.exists_bound_of_continuousOn
    ((hF_cd.continuous.comp hφ_cont).continuousOn)
  have hdF_cd : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (pderivE4 (spatialIdx4 i) F) :=
    fun i => contDiffOn_univ.mp (contDiffOn_pderivE4_top isOpen_univ hF_cd.contDiffOn (spatialIdx4 i))
  have hdF_per : ∀ (i : Fin 3) (z : SpacetimePt4) (k : Fin 3),
      pderivE4 (spatialIdx4 i) F (z + (2 * P_box) • basisE4 (spatialIdx4 k)) =
        pderivE4 (spatialIdx4 i) F z := by
    intro i z k
    have htr : HasFDerivAt (fun q : SpacetimePt4 => q + (2 * P_box) • basisE4 (spatialIdx4 k))
        (ContinuousLinearMap.id ℝ SpacetimePt4) z := by
      simpa using (hasFDerivAt_id z).add_const ((2 * P_box) • basisE4 (spatialIdx4 k))
    have hfn : F = F ∘ (fun q => q + (2 * P_box) • basisE4 (spatialIdx4 k)) :=
      funext fun q => (hF_per q k).symm
    conv_rhs => rw [hfn]
    dsimp only [pderivE4]
    have hd := ((hF_cd.differentiable (by simp)).differentiableAt.hasFDerivAt.comp z htr).fderiv
    rw [hd]; rfl
  obtain ⟨L₀, hL₀⟩ := hK_cpt.exists_bound_of_continuousOn
    ((continuous_finsetSum Finset.univ fun i _ =>
      ((hdF_cd i).continuous.comp hφ_cont).abs).continuousOn)
  let B_F : ℝ := max 0 B₀
  let L_F : ℝ := max 0 L₀
  refine ⟨B_F, L_F, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · intro s hs x
    have hs_m : s ∈ Icc (- max 0 T) (max 0 T) :=
      ⟨by linarith [hs.1, le_max_right (0 : ℝ) T], by linarith [hs.2, le_max_right (0 : ℝ) T]⟩
    rw [← periodic_eq_at_periodicRep3 (F := fun v => F (mkSpacetimePt4 s v)) (fun v k => by rw [hsh_eq, hF_per]) x]
    have hb := hB₀ (s, periodicRep3 P_box x) ⟨hs_m, periodicRep3_mem_closedBall hP_box x⟩
    rw [Real.norm_eq_abs] at hb
    exact le_trans hb (le_max_right 0 B₀)
  · intro s hs x y
    have hs_m : s ∈ Icc (- max 0 T) (max 0 T) :=
      ⟨by linarith [hs.1, le_max_right (0 : ℝ) T], by linarith [hs.2, le_max_right (0 : ℝ) T]⟩
    have hd_pt : ∀ w : Vec3, ∑ i : Fin 3, |pderivE4 (spatialIdx4 i) F (mkSpacetimePt4 s w)| ≤ L_F := by
      intro w
      have hper_dw : ∀ i : Fin 3,
          pderivE4 (spatialIdx4 i) F (mkSpacetimePt4 s w) =
            pderivE4 (spatialIdx4 i) F (mkSpacetimePt4 s (periodicRep3 P_box w)) :=
        fun i => (periodic_eq_at_periodicRep3 (F := fun v => pderivE4 (spatialIdx4 i) F (mkSpacetimePt4 s v)) (fun v k => by rw [hsh_eq, hdF_per]) w).symm
      simp_rw [hper_dw]
      have hl := hL₀ (s, periodicRep3 P_box w) ⟨hs_m, periodicRep3_mem_closedBall hP_box w⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hl
      exact le_trans hl (le_max_right 0 L₀)
    let γ_fn : ℝ → ℝ := fun t => F (mkSpacetimePt4 s (x + t • (y - x)))
    let γ'_fn : ℝ → ℝ := fun t =>
      ∑ i : Fin 3, (y i - x i) * pderivE4 (spatialIdx4 i) F (mkSpacetimePt4 s (x + t • (y - x)))
    have hγ_d : ∀ t : ℝ, HasDerivAt γ_fn (γ'_fn t) t ∧ |γ'_fn t| ≤ L_F * ‖y - x‖ := by
      intro t
      let z_t := mkSpacetimePt4 s (x + t • (y - x))
      let v4 : SpacetimePt4 := ∑ i : Fin 3, (y i - x i) • basisE4 (spatialIdx4 i)
      have hline : HasDerivAt (fun τ : ℝ => mkSpacetimePt4 s (x + τ • (y - x))) v4 t := by
        have hfn_l : (fun τ : ℝ => mkSpacetimePt4 s (x + τ • (y - x))) =
            fun τ : ℝ => mkSpacetimePt4 s x + τ • v4 := by
          funext τ; ext μ
          by_cases hμ : μ = 0
          · subst hμ; simp [mkSpacetimePt4, v4, basisE4, spatialIdx4]
          · have hμ_cases : μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp_all
            rcases hμ_cases with rfl | rfl | rfl <;>
              (dsimp only [v4]; simp [mkSpacetimePt4, Fin.sum_univ_three, basisE4, spatialIdx4])
        rw [hfn_l]
        simpa using ((hasDerivAt_id t).smul_const v4).const_add (mkSpacetimePt4 s x)
      have hd_comp := ((hF_cd.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hline
      have hval : (fderiv ℝ F z_t) v4 = γ'_fn t := by
        dsimp only [v4, γ'_fn, z_t, pderivE4]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rw [hval] at hd_comp
      refine ⟨hd_comp, ?_⟩
      calc |γ'_fn t|
          ≤ ∑ i : Fin 3, |(y i - x i) * pderivE4 (spatialIdx4 i) F (mkSpacetimePt4 s (x + t • (y - x)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ‖y - x‖ * |pderivE4 (spatialIdx4 i) F (mkSpacetimePt4 s (x + t • (y - x)))| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have hc : |y i - x i| ≤ ‖y - x‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (y - x) i
            exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = ‖y - x‖ * ∑ i : Fin 3, |pderivE4 (spatialIdx4 i) F (mkSpacetimePt4 s (x + t • (y - x)))| := by
            rw [← Finset.mul_sum]
        _ ≤ ‖y - x‖ * L_F := mul_le_mul_of_nonneg_left (hd_pt _) (norm_nonneg _)
        _ = L_F * ‖y - x‖ := mul_comm _ _
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ_fn) (f' := γ'_fn) (C := L_F * ‖y - x‖) (s := Icc (0 : ℝ) 1)
      (fun t _ => (hγ_d t).1.hasDerivWithinAt)
      (fun t _ => by rw [Real.norm_eq_abs]; exact (hγ_d t).2)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hmv
    have hγ1 : γ_fn 1 = F (mkSpacetimePt4 s y) := by
      dsimp only [γ_fn]; rw [one_smul, add_sub_cancel]
    have hγ0 : γ_fn 0 = F (mkSpacetimePt4 s x) := by
      dsimp only [γ_fn]; rw [zero_smul, add_zero]
    rwa [hγ1, hγ0] at hmv

/-- Uniform convergence of `trilinearInterp3 P_box (N_seq n) (gridWaveRHS ...)` to `contWaveRHS`
on `Icc a b × ℝ³` along any refining mesh sequence `2 * P_box / N_seq n → 0`. -/
private lemma tendsto_uniform_trilinear_gridWaveRHS {P_box : ℝ} (hP_box : 0 < P_box)
    {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    (hP_per : ∀ (z : SpacetimePt4) (i : Fin 3) (lam : Fin 4),
      P (z + (2 * P_box) • basisE4 (spatialIdx4 i)) lam = P z lam)
    {a b : ℝ}
    (N_seq : ℕ → ℕ) [∀ n, NeZero (N_seq n)]
    (hN_tend : Tendsto (fun n : ℕ => 2 * P_box / (N_seq n : ℝ)) atTop (𝓝 0))
    (w_seq : ∀ n : ℕ, ℝ → GridWaveState (N_seq n))
    (hw_sym : ∀ n s m c, (w_seq n s m c).IsSymm)
    (hw_near : ∀ n, ∀ s ∈ Icc a b, ∀ m, matL1Norm4 (w_seq n s m 0 - etaMat4) ≤ 1 / 10)
    {B_sup : ℝ} (hB_pos : 0 < B_sup)
    (hw_sup3 : ∀ n, ∀ s ∈ Icc a b,
      gridWaveStateSupSum (2 * P_box / (N_seq n : ℝ)) 3 (w_seq n s) ≤ B_sup)
    (W₀ : ℝ → Vec3 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
    (dW_sp : Fin 3 → ℝ → Vec3 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
    (hW₀_conv : ∀ (c : Fin 5) (μ ν : Fin 4) {ε : ℝ}, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ∈ Icc a b, ∀ x : Vec3,
        |trilinearInterp3 P_box (N_seq n) (fun m => w_seq n s m c μ ν) x -
          W₀ s x c μ ν| < ε)
    (hdW_conv : ∀ (i : Fin 3) (c : Fin 5) (μ ν : Fin 4) {ε : ℝ}, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ∈ Icc a b, ∀ x : Vec3,
        |trilinearInterp3 P_box (N_seq n)
          (gridFwdDiff (2 * P_box / (N_seq n : ℝ)) i (fun m => w_seq n s m c μ ν)) x -
          dW_sp i s x c μ ν| < ε)
    (c₀ : Fin 5) (μ₀ ν₀ : Fin 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ∈ Icc a b, ∀ x : Vec3,
      |trilinearInterp3 P_box (N_seq n)
        (fun m => gridWaveRHS P_box (N_seq n) P s (w_seq n s) m c₀ μ₀ ν₀) x -
        contWaveRHS P (mkSpacetimePt4 s x) (W₀ s x) (fun i => dW_sp i s x) c₀ μ₀ ν₀| < ε := by
  let T_max : ℝ := max (|a|) (|b|) + 1
  have hI_sub : Icc a b ⊆ Icc (-T_max) T_max := fun s hs =>
    ⟨by dsimp only [T_max]; linarith [hs.1, neg_le_abs a, le_max_left |a| |b|],
     by dsimp only [T_max]; linarith [hs.2, le_abs_self b, le_max_right |a| |b|]⟩
  obtain ⟨C_rhs_d1, hCrhs_nn, hrhs_d1_all⟩ :=
    exists_gridWaveRHS_fwdDiff_bound hP_box hP_cd hP_per T_max hB_pos
  have hdP_per : ∀ (e : Fin 4) (z : SpacetimePt4) (k : Fin 3) (lam : Fin 4),
      pderivE4 e (fun q => P q lam) (z + (2 * P_box) • basisE4 (spatialIdx4 k)) =
        pderivE4 e (fun q => P q lam) z := by
    intro e z k lam
    have htr : HasFDerivAt (fun q : SpacetimePt4 => q + (2 * P_box) • basisE4 (spatialIdx4 k))
        (ContinuousLinearMap.id ℝ SpacetimePt4) z := by
      simpa using (hasFDerivAt_id z).add_const ((2 * P_box) • basisE4 (spatialIdx4 k))
    have hfn : (fun q => P q lam) =
        (fun q => P q lam) ∘ (fun q => q + (2 * P_box) • basisE4 (spatialIdx4 k)) :=
      funext fun q => (hP_per q k lam).symm
    conv_rhs => rw [hfn]
    dsimp only [pderivE4]
    have hd := (((hP_cd lam).differentiable (by simp)).differentiableAt.hasFDerivAt.comp z htr).fderiv
    rw [hd]; rfl
  choose B_P L_P hBP_nn hLP_nn hBP_bd hLP_lip using fun lam : Fin 4 =>
    exists_periodic_spacetime_bound_and_xlip hP_box T_max (hP_cd lam) (fun z k => hP_per z k lam)
  choose B_dP L_dP hBdP_nn hLdP_nn hBdP_bd hLdP_lip using fun p : Fin 4 × Fin 4 =>
    exists_periodic_spacetime_bound_and_xlip hP_box T_max
      (contDiffOn_univ.mp (contDiffOn_pderivE4_top isOpen_univ (hP_cd p.2).contDiffOn p.1))
      (fun z k => hdP_per p.1 z k p.2)
  let B_Ptot : ℝ := ∑ lam : Fin 4, B_P lam + ∑ p : Fin 4 × Fin 4, B_dP p
  let L_Ptot : ℝ := ∑ lam : Fin 4, L_P lam + ∑ p : Fin 4 × Fin 4, L_dP p
  have hBPt_nn : 0 ≤ B_Ptot := add_nonneg (Finset.sum_nonneg fun l _ => hBP_nn l)
    (Finset.sum_nonneg fun p _ => hBdP_nn p)
  have hLPt_nn : 0 ≤ L_Ptot := add_nonneg (Finset.sum_nonneg fun l _ => hLP_nn l)
    (Finset.sum_nonneg fun p _ => hLdP_nn p)
  let R_big : ℝ := B_sup + B_Ptot + 2
  have hR_pos : 0 < R_big := by dsimp only [R_big]; positivity
  obtain ⟨δ_uc, hδuc_pos, hδuc⟩ :=
    exists_algWaveRHSEval_uniform_cont hR_pos c₀ μ₀ ν₀ (show 0 < ε / 2 by positivity)
  let δ_in : ℝ := min (δ_uc / 4) (1 / 640)
  have hδin_pos : 0 < δ_in := lt_min (by positivity) (by norm_num)
  choose N_w0 hN_w0 using fun (p : Fin 5 × Fin 4 × Fin 4) => hW₀_conv p.1 p.2.1 p.2.2 hδin_pos
  choose N_dw hN_dw using fun (p : Fin 3 × Fin 5 × Fin 4 × Fin 4) =>
    hdW_conv p.1 p.2.1 p.2.2.1 p.2.2.2 hδin_pos
  have hh_small : ∀ᶠ n in atTop,
      (2 * P_box / (N_seq n : ℝ)) * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1) <
        min (ε / 2) δ_in := by
    have ht0 : Tendsto (fun n : ℕ =>
        (2 * P_box / (N_seq n : ℝ)) * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1))
        atTop (𝓝 0) := by
      simpa using hN_tend.mul_const (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1)
    exact ht0.eventually (gt_mem_nhds (lt_min (by positivity) hδin_pos))
  obtain ⟨N_h, hN_h⟩ := Filter.eventually_atTop.mp hh_small
  let N₀ : ℕ := max N_h (max (Finset.univ.sup N_w0) (Finset.univ.sup N_dw))
  refine ⟨N₀, fun n hn s hs x => ?_⟩
  let h : ℝ := 2 * P_box / (N_seq n : ℝ)
  have hN_pos : (0 : ℝ) < (N_seq n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (N_seq n))
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hhn_bd := hN_h n (le_trans (le_max_left _ _) hn)
  let m_x := floorGrid3 P_box (N_seq n) x
  have herr_interp :
      |trilinearInterp3 P_box (N_seq n)
        (fun m => gridWaveRHS P_box (N_seq n) P s (w_seq n s) m c₀ μ₀ ν₀) x -
        gridWaveRHS P_box (N_seq n) P s (w_seq n s) m_x c₀ μ₀ ν₀| < ε / 2 := by
    have hfl := trilinearInterp3_sub_floorGrid3 hP_box (N_seq n)
      (fun m => gridWaveRHS P_box (N_seq n) P s (w_seq n s) m c₀ μ₀ ν₀) x
    have hsum_le : ∑ i : Fin 3, gridSupNorm (gridFwdDiff h i
        (fun m => gridWaveRHS P_box (N_seq n) P s (w_seq n s) m c₀ μ₀ ν₀)) ≤ 3 * C_rhs_d1 := by
      calc ∑ i : Fin 3, _ ≤ ∑ _i : Fin 3, C_rhs_d1 := Finset.sum_le_sum fun i _ =>
            hrhs_d1_all (N_seq n) s (hI_sub hs) (w_seq n s) (hw_sym n s)
              (fun m => le_trans (hw_near n s hs m) (by norm_num)) (hw_sup3 n s hs) i c₀ μ₀ ν₀
        _ = 3 * C_rhs_d1 := by simp [Finset.sum_const, nsmul_eq_mul]
    have h1 := le_trans hfl (mul_le_mul_of_nonneg_left hsum_le hh_pos.le)
    have h2 : h * (3 * C_rhs_d1) ≤ h * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hB_pos, hLPt_nn]) hh_pos.le
    exact lt_of_le_of_lt (le_trans h1 h2) (lt_of_lt_of_le hhn_bd (min_le_left _ _))
  let z_m := mkSpacetimePt4 s (gridPoint3 P_box (N_seq n) m_x)
  let z_x := mkSpacetimePt4 s x
  let X_disc : WaveEvalTuple :=
    (fun c α β => w_seq n s m_x c α β,
     fun i c α β => gridCenDiff h i (fun m => w_seq n s m c α β) m_x,
     fun lam => P z_m lam,
     fun a lam => pderivE4 a (fun q => P q lam) z_m)
  let X_cont : WaveEvalTuple :=
    (fun c α β => W₀ s x c α β,
     fun i c α β => dW_sp i s x c α β,
     fun lam => P z_x lam,
     fun a lam => pderivE4 a (fun q => P q lam) z_x)
  have htri3_le : ∀ (c : Fin 5) (α β : Fin 4) (r : ℕ), r ≤ 3 →
      gridDiffSupNorm h r (fun m => w_seq n s m c α β) ≤ B_sup := by
    intro c α β r hr
    exact le_trans (gridDiffSupNorm_mono h hr _)
      (le_trans
        (le_trans (Finset.single_le_sum (f := fun ν' => gridDiffSupNorm h 3 (fun m => w_seq n s m c α ν'))
          (fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ β))
          (le_trans (Finset.single_le_sum (f := fun μ' => ∑ ν', gridDiffSupNorm h 3 (fun m => w_seq n s m c μ' ν'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ α))
            (Finset.single_le_sum (f := fun c' => ∑ μ', ∑ ν', gridDiffSupNorm h 3 (fun m => w_seq n s m c' μ' ν'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _)
              (Finset.mem_univ c))))
        (hw_sup3 n s hs))
  have hw0_close : ∀ c α β, |X_disc.1 c α β - X_cont.1 c α β| < 2 * δ_in := by
    intro c α β
    have hn_ge : n ≥ N_w0 (c, α, β) :=
      le_trans (Finset.le_sup (Finset.mem_univ (c, α, β)))
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    have hc1 := hN_w0 (c, α, β) n hn_ge s hs x
    have hc2 := trilinearInterp3_sub_floorGrid3 hP_box (N_seq n) (fun m => w_seq n s m c α β) x
    have hsum1 : ∑ i : Fin 3, gridSupNorm (gridFwdDiff h i (fun m => w_seq n s m c α β)) ≤ 3 * B_sup := by
      calc ∑ i : Fin 3, _ ≤ ∑ _i : Fin 3, B_sup := Finset.sum_le_sum fun i _ =>
            le_trans (Finset.single_le_sum (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun m => w_seq n s m c α β)))
              (fun _ _ => gridSupNorm_nonneg _) (mem_multiIndicesUpTo3_iff.mpr (show [i].length ≤ 1 by simp)))
              (htri3_le c α β 1 (by decide))
        _ = 3 * B_sup := by simp [Finset.sum_const, nsmul_eq_mul]
    have hc2' : |X_disc.1 c α β - trilinearInterp3 P_box (N_seq n) (fun m => w_seq n s m c α β) x| < δ_in := by
      rw [abs_sub_comm]
      have h1 := le_trans hc2 (mul_le_mul_of_nonneg_left hsum1 hh_pos.le)
      have h2 : h * (3 * B_sup) ≤ h * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hCrhs_nn, hB_pos, hLPt_nn]) hh_pos.le
      exact lt_of_le_of_lt (le_trans h1 h2) (lt_of_lt_of_le hhn_bd (min_le_right _ _))
    have ht := abs_add_le
      (X_disc.1 c α β - trilinearInterp3 P_box (N_seq n) (fun m => w_seq n s m c α β) x)
      (trilinearInterp3 P_box (N_seq n) (fun m => w_seq n s m c α β) x - X_cont.1 c α β)
    have heq : (X_disc.1 c α β - trilinearInterp3 P_box (N_seq n) (fun m => w_seq n s m c α β) x) +
        (trilinearInterp3 P_box (N_seq n) (fun m => w_seq n s m c α β) x - X_cont.1 c α β) =
        X_disc.1 c α β - X_cont.1 c α β := by ring
    rw [heq] at ht; linarith
  have hdw_close : ∀ i c α β, |X_disc.2.1 i c α β - X_cont.2.1 i c α β| < 2 * δ_in := by
    intro i c α β
    have hn_ge : n ≥ N_dw (i, c, α, β) :=
      le_trans (Finset.le_sup (Finset.mem_univ (i, c, α, β)))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    have hc1 := hN_dw (i, c, α, β) n hn_ge s hs x
    have hc_fl := trilinearInterp3_sub_floorGrid3 hP_box (N_seq n)
      (gridFwdDiff h i (fun m => w_seq n s m c α β)) x
    have h2_le := htri3_le c α β 2 (by decide)
    have hsum2 : ∑ j : Fin 3, gridSupNorm (gridFwdDiff h j (gridFwdDiff h i (fun m => w_seq n s m c α β))) ≤
        3 * B_sup := by
      calc ∑ j : Fin 3, _ ≤ ∑ _j : Fin 3, B_sup := Finset.sum_le_sum fun j _ =>
            le_trans (Finset.single_le_sum
              (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun m => w_seq n s m c α β)))
              (fun _ _ => gridSupNorm_nonneg _)
              (mem_multiIndicesUpTo3_iff.mpr (show [j, i].length ≤ 2 by simp))) h2_le
        _ = 3 * B_sup := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcen_sub : |gridCenDiff h i (fun m => w_seq n s m c α β) m_x -
        gridFwdDiff h i (fun m => w_seq n s m c α β) m_x| ≤ (1 / 2 : ℝ) * h * B_sup := by
      have hid : gridCenDiff h i (fun m => w_seq n s m c α β) m_x -
          gridFwdDiff h i (fun m => w_seq n s m c α β) m_x =
          - (1 / 2 : ℝ) * h * gridFwdDiff h i (gridFwdDiff h i (fun m => w_seq n s m c α β))
            (m_x - gridBasis3 (N_seq n) i) := by
        dsimp only [gridCenDiff, gridFwdDiff]
        rw [sub_add_cancel]; field_simp [hh_pos.ne']; ring
      rw [hid, abs_mul, abs_mul, show |(- (1 / 2 : ℝ))| = 1 / 2 by norm_num, abs_of_nonneg hh_pos.le]
      have hd2 := le_trans (abs_le_gridSupNorm _ (m_x - gridBasis3 (N_seq n) i))
        (le_trans (Finset.single_le_sum
          (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun m => w_seq n s m c α β)))
          (fun _ _ => gridSupNorm_nonneg _)
          (mem_multiIndicesUpTo3_iff.mpr (show [i, i].length ≤ 2 by simp))) h2_le)
      exact mul_le_mul_of_nonneg_left hd2 (by positivity)
    have hdisc_tri : |X_disc.2.1 i c α β -
        trilinearInterp3 P_box (N_seq n) (gridFwdDiff h i (fun m => w_seq n s m c α β)) x| < δ_in := by
      dsimp only [X_disc]
      have ht := abs_add_le
        (gridCenDiff h i (fun m => w_seq n s m c α β) m_x -
          gridFwdDiff h i (fun m => w_seq n s m c α β) m_x)
        (gridFwdDiff h i (fun m => w_seq n s m c α β) m_x -
          trilinearInterp3 P_box (N_seq n) (gridFwdDiff h i (fun m => w_seq n s m c α β)) x)
      rw [abs_sub_comm (gridFwdDiff h i _ m_x)] at ht
      have heq : (gridCenDiff h i (fun m => w_seq n s m c α β) m_x -
          gridFwdDiff h i (fun m => w_seq n s m c α β) m_x) +
        (gridFwdDiff h i (fun m => w_seq n s m c α β) m_x -
          trilinearInterp3 P_box (N_seq n) (gridFwdDiff h i (fun m => w_seq n s m c α β)) x) =
        gridCenDiff h i (fun m => w_seq n s m c α β) m_x -
          trilinearInterp3 P_box (N_seq n) (gridFwdDiff h i (fun m => w_seq n s m c α β)) x := by ring
      rw [heq] at ht
      have h1 := le_trans hc_fl (mul_le_mul_of_nonneg_left hsum2 hh_pos.le)
      have hcomb : (1 / 2 : ℝ) * h * B_sup + h * (3 * B_sup) ≤
          h * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1) := by
        have hsub : h * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1) -
            ((1 / 2 : ℝ) * h * B_sup + h * (3 * B_sup)) =
            h * (3 * C_rhs_d1 + (1 / 2 : ℝ) * B_sup + 3 * L_Ptot + 1) := by ring
        have hpos_r : 0 ≤ h * (3 * C_rhs_d1 + (1 / 2 : ℝ) * B_sup + 3 * L_Ptot + 1) :=
          mul_nonneg hh_pos.le (by linarith [hCrhs_nn, hB_pos, hLPt_nn])
        linarith
      exact lt_of_le_of_lt (le_trans ht (le_trans (add_le_add hcen_sub h1) hcomb))
        (lt_of_lt_of_le hhn_bd (min_le_right _ _))
    have ht2 := abs_add_le
      (X_disc.2.1 i c α β -
        trilinearInterp3 P_box (N_seq n) (gridFwdDiff h i (fun m => w_seq n s m c α β)) x)
      (trilinearInterp3 P_box (N_seq n) (gridFwdDiff h i (fun m => w_seq n s m c α β)) x -
        X_cont.2.1 i c α β)
    have heq2 : (X_disc.2.1 i c α β -
        trilinearInterp3 P_box (N_seq n) (gridFwdDiff h i (fun m => w_seq n s m c α β)) x) +
      (trilinearInterp3 P_box (N_seq n) (gridFwdDiff h i (fun m => w_seq n s m c α β)) x -
        X_cont.2.1 i c α β) = X_disc.2.1 i c α β - X_cont.2.1 i c α β := by ring
    rw [heq2] at ht2; linarith
  have hP_close : (∀ lam, |X_disc.2.2.1 lam - X_cont.2.2.1 lam| < δ_in) ∧
      (∀ a lam, |X_disc.2.2.2 a lam - X_cont.2.2.2 a lam| < δ_in) := by
    have hsh_eq : ∀ (v : Vec3) (k : Fin 3),
        mkSpacetimePt4 s (v + (2 * P_box) • basisVec3 k) =
          mkSpacetimePt4 s v + (2 * P_box) • basisE4 (spatialIdx4 k) :=
      fun v k => mkSpacetimePt4_add_smul_spatial s (2 * P_box) v k
    refine ⟨fun lam => ?_, fun a lam => ?_⟩
    · obtain ⟨x_near, hx_eq, hx_dist⟩ := periodic_gridPoint3_floorGrid3 hP_box (N_seq n)
        (F := fun y => P (mkSpacetimePt4 s y) lam)
        (fun y k => by rw [hsh_eq, hP_per]) x
      dsimp only [X_disc, X_cont, z_m, z_x]; rw [hx_eq]
      have hnx : ‖x_near - x‖ ≤ 3 * h := by rw [norm_sub_rev]; exact hx_dist
      have hl : |P (mkSpacetimePt4 s x_near) lam - P (mkSpacetimePt4 s x) lam| ≤ L_P lam * (3 * h) :=
        le_trans (hLP_lip lam s (hI_sub hs) x x_near) (mul_le_mul_of_nonneg_left hnx (hLP_nn lam))
      have hLP_le : L_P lam ≤ L_Ptot := le_trans
        (Finset.single_le_sum (fun l _ => hLP_nn l) (Finset.mem_univ lam))
        (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hLdP_nn p))
      have hcomb : L_P lam * (3 * h) ≤ (2 * P_box / (N_seq n : ℝ)) * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1) := by
        change L_P lam * (3 * h) ≤ h * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1)
        have hm := mul_le_mul_of_nonneg_right hLP_le (by positivity : 0 ≤ 3 * h)
        linarith [mul_nonneg hh_pos.le (by linarith [hCrhs_nn, hB_pos] : 0 ≤ 3 * C_rhs_d1 + 4 * B_sup + 1)]
      exact lt_of_le_of_lt (le_trans hl hcomb) (lt_of_lt_of_le hhn_bd (min_le_right _ _))
    · obtain ⟨x_near, hx_eq, hx_dist⟩ := periodic_gridPoint3_floorGrid3 hP_box (N_seq n)
        (F := fun y => pderivE4 a (fun q => P q lam) (mkSpacetimePt4 s y))
        (fun y k => by rw [hsh_eq, hdP_per]) x
      dsimp only [X_disc, X_cont, z_m, z_x]; rw [hx_eq]
      have hnx : ‖x_near - x‖ ≤ 3 * h := by rw [norm_sub_rev]; exact hx_dist
      have hl : |pderivE4 a (fun q => P q lam) (mkSpacetimePt4 s x_near) -
          pderivE4 a (fun q => P q lam) (mkSpacetimePt4 s x)| ≤ L_dP (a, lam) * (3 * h) :=
        le_trans (hLdP_lip (a, lam) s (hI_sub hs) x x_near)
          (mul_le_mul_of_nonneg_left hnx (hLdP_nn (a, lam)))
      have hLdP_le : L_dP (a, lam) ≤ L_Ptot := le_trans
        (Finset.single_le_sum (fun p _ => hLdP_nn p) (Finset.mem_univ (a, lam)))
        (le_add_of_nonneg_left (Finset.sum_nonneg fun l _ => hLP_nn l))
      have hcomb : L_dP (a, lam) * (3 * h) ≤ (2 * P_box / (N_seq n : ℝ)) * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1) := by
        change L_dP (a, lam) * (3 * h) ≤ h * (3 * C_rhs_d1 + 4 * B_sup + 3 * L_Ptot + 1)
        have hm := mul_le_mul_of_nonneg_right hLdP_le (by positivity : 0 ≤ 3 * h)
        linarith [mul_nonneg hh_pos.le (by linarith [hCrhs_nn, hB_pos] : 0 ≤ 3 * C_rhs_d1 + 4 * B_sup + 1)]
      exact lt_of_le_of_lt (le_trans hl hcomb) (lt_of_lt_of_le hhn_bd (min_le_right _ _))
  have hXd_ball : X_disc ∈ waveEvalBall R_big := by
    refine ⟨?_, fun c α β => ?_, fun i c α β => ?_, fun lam => ?_, fun a lam => ?_⟩
    · have heq : Matrix.of (X_disc.1 0) = w_seq n s m_x 0 := by ext p q; rfl
      rw [heq, symPart4_eq_self (hw_sym n s m_x 0)]
      exact le_trans (hw_near n s hs m_x) (by norm_num)
    · have h1 := le_trans (abs_le_gridSupNorm (fun m => w_seq n s m c α β) m_x)
        (le_trans (Finset.single_le_sum (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun m => w_seq n s m c α β)))
          (fun _ _ => gridSupNorm_nonneg _) (mem_multiIndicesUpTo3_iff.mpr (show ([] : List (Fin 3)).length ≤ 0 by simp)))
          (htri3_le c α β 0 (Nat.zero_le 3)))
      dsimp only [X_disc, R_big]; linarith [hBPt_nn]
    · have hce : gridCenDiff h i (fun m => w_seq n s m c α β) m_x =
          (1 / 2 : ℝ) * (gridFwdDiff h i (fun m => w_seq n s m c α β) m_x +
            gridFwdDiff h i (fun m => w_seq n s m c α β) (m_x - gridBasis3 (N_seq n) i)) := by
        dsimp only [gridCenDiff, gridFwdDiff]; rw [sub_add_cancel]; ring
      have hcen : |gridCenDiff h i (fun m => w_seq n s m c α β) m_x| ≤ B_sup := by
        rw [hce, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        have hf1 := le_trans (Finset.single_le_sum
          (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun m => w_seq n s m c α β)))
          (fun _ _ => gridSupNorm_nonneg _)
          (mem_multiIndicesUpTo3_iff.mpr (show [i].length ≤ 1 by simp)))
          (htri3_le c α β 1 (by decide))
        have ha := le_trans (abs_le_gridSupNorm (gridFwdDiff h i (fun m => w_seq n s m c α β)) m_x) hf1
        have hb := le_trans (abs_le_gridSupNorm (gridFwdDiff h i (fun m => w_seq n s m c α β))
          (m_x - gridBasis3 (N_seq n) i)) hf1
        linarith [abs_add_le (gridFwdDiff h i (fun m => w_seq n s m c α β) m_x)
          (gridFwdDiff h i (fun m => w_seq n s m c α β) (m_x - gridBasis3 (N_seq n) i))]
      dsimp only [X_disc, R_big]; linarith [hBPt_nn]
    · have h1 := le_trans (hBP_bd lam s (hI_sub hs) (gridPoint3 P_box (N_seq n) m_x))
        (le_trans (Finset.single_le_sum (s := Finset.univ) (fun l _ => hBP_nn l) (Finset.mem_univ lam))
          (le_add_of_nonneg_right (Finset.sum_nonneg (s := Finset.univ) fun p _ => hBdP_nn p)))
      dsimp only [X_disc, z_m, R_big]; linarith [hB_pos]
    · have h1 := le_trans (hBdP_bd (a, lam) s (hI_sub hs) (gridPoint3 P_box (N_seq n) m_x))
        (le_trans (Finset.single_le_sum (s := Finset.univ) (fun p _ => hBdP_nn p) (Finset.mem_univ (a, lam)))
          (le_add_of_nonneg_left (Finset.sum_nonneg (s := Finset.univ) fun l _ => hBP_nn l)))
      dsimp only [X_disc, z_m, R_big]; linarith [hB_pos]
  have hXc_ball : X_cont ∈ waveEvalBall R_big := by
    have hδ_le : 2 * δ_in ≤ 1 / 320 := by
      have : δ_in ≤ 1 / 640 := min_le_right _ _; linarith
    refine ⟨?_, fun c α β => ?_, fun i c α β => ?_, fun lam => ?_, fun a lam => ?_⟩
    · have hdiff : matL1Norm4 (symPart4 (Matrix.of (X_cont.1 0)) - symPart4 (Matrix.of (X_disc.1 0))) ≤ 1 / 20 := by
        dsimp only [matL1Norm4, symPart4]
        calc ∑ α : Fin 4, ∑ β : Fin 4, |_ - _|
            ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, (1 / 320 : ℝ) := by
              refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
              dsimp only [Matrix.sub_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
                Matrix.transpose_apply]
              have h1 := (hw0_close 0 α β).le
              have h2 := (hw0_close 0 β α).le
              have halg : (1 / 2 : ℝ) * (X_cont.1 0 α β + X_cont.1 0 β α) -
                  (1 / 2 : ℝ) * (X_disc.1 0 α β + X_disc.1 0 β α) =
                  (1 / 2 : ℝ) * ((X_cont.1 0 α β - X_disc.1 0 α β) + (X_cont.1 0 β α - X_disc.1 0 β α)) := by ring
              rw [halg, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
              have ht := abs_add_le (X_cont.1 0 α β - X_disc.1 0 α β) (X_cont.1 0 β α - X_disc.1 0 β α)
              rw [abs_sub_comm] at h1; rw [abs_sub_comm] at h2
              linarith
          _ = 1 / 20 := by simp [Finset.sum_const, nsmul_eq_mul]; norm_num
      have hd10 : matL1Norm4 (symPart4 (Matrix.of (X_disc.1 0)) - etaMat4) ≤ 1 / 10 := by
        have heq : Matrix.of (X_disc.1 0) = w_seq n s m_x 0 := by ext p q; rfl
        rw [heq, symPart4_eq_self (hw_sym n s m_x 0)]
        exact hw_near n s hs m_x
      have htri_l1 : matL1Norm4 (symPart4 (Matrix.of (X_cont.1 0)) - etaMat4) ≤
          matL1Norm4 (symPart4 (Matrix.of (X_cont.1 0)) - symPart4 (Matrix.of (X_disc.1 0))) +
          matL1Norm4 (symPart4 (Matrix.of (X_disc.1 0)) - etaMat4) := by
        have heq : symPart4 (Matrix.of (X_cont.1 0)) - etaMat4 =
            (symPart4 (Matrix.of (X_cont.1 0)) - symPart4 (Matrix.of (X_disc.1 0))) +
            (symPart4 (Matrix.of (X_disc.1 0)) - etaMat4) := by ext p q; simp
        rw [heq]; exact matL1Norm4_add_le _ _
      linarith
    · have h1 := hXd_ball.2.1 c α β -- wait: X_disc ≤ B_sup + B_Ptot + 2? No, prove ≤ B_sup + 1 directly!
      have hd_le : |X_disc.1 c α β| ≤ B_sup :=
        le_trans (abs_le_gridSupNorm (fun m => w_seq n s m c α β) m_x)
          (le_trans (Finset.single_le_sum (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun m => w_seq n s m c α β)))
            (fun _ _ => gridSupNorm_nonneg _) (mem_multiIndicesUpTo3_iff.mpr (show ([] : List (Fin 3)).length ≤ 0 by simp)))
            (htri3_le c α β 0 (Nat.zero_le 3)))
      have hc := (hw0_close c α β).le
      have ht := abs_add_le (X_cont.1 c α β - X_disc.1 c α β) (X_disc.1 c α β)
      rw [sub_add_cancel] at ht; rw [abs_sub_comm] at hc
      dsimp only [R_big]; linarith [hBPt_nn]
    · have hce : gridCenDiff h i (fun m => w_seq n s m c α β) m_x =
          (1 / 2 : ℝ) * (gridFwdDiff h i (fun m => w_seq n s m c α β) m_x +
            gridFwdDiff h i (fun m => w_seq n s m c α β) (m_x - gridBasis3 (N_seq n) i)) := by
        dsimp only [gridCenDiff, gridFwdDiff]; rw [sub_add_cancel]; ring
      have hd_le : |X_disc.2.1 i c α β| ≤ B_sup := by
        dsimp only [X_disc]; rw [hce, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        have hf1 := le_trans (Finset.single_le_sum
          (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun m => w_seq n s m c α β)))
          (fun _ _ => gridSupNorm_nonneg _)
          (mem_multiIndicesUpTo3_iff.mpr (show [i].length ≤ 1 by simp)))
          (htri3_le c α β 1 (by decide))
        have ha := le_trans (abs_le_gridSupNorm (gridFwdDiff h i (fun m => w_seq n s m c α β)) m_x) hf1
        have hb := le_trans (abs_le_gridSupNorm (gridFwdDiff h i (fun m => w_seq n s m c α β))
          (m_x - gridBasis3 (N_seq n) i)) hf1
        linarith [abs_add_le (gridFwdDiff h i (fun m => w_seq n s m c α β) m_x)
          (gridFwdDiff h i (fun m => w_seq n s m c α β) (m_x - gridBasis3 (N_seq n) i))]
      have hc := (hdw_close i c α β).le
      have ht := abs_add_le (X_cont.2.1 i c α β - X_disc.2.1 i c α β) (X_disc.2.1 i c α β)
      rw [sub_add_cancel] at ht; rw [abs_sub_comm] at hc
      dsimp only [R_big]; linarith [hBPt_nn]
    · have h1 := le_trans (hBP_bd lam s (hI_sub hs) x)
        (le_trans (Finset.single_le_sum (s := Finset.univ) (fun l _ => hBP_nn l) (Finset.mem_univ lam))
          (le_add_of_nonneg_right (Finset.sum_nonneg (s := Finset.univ) fun p _ => hBdP_nn p)))
      dsimp only [X_cont, z_x, R_big]; linarith [hB_pos]
    · have h1 := le_trans (hBdP_bd (a, lam) s (hI_sub hs) x)
        (le_trans (Finset.single_le_sum (s := Finset.univ) (fun p _ => hBdP_nn p) (Finset.mem_univ (a, lam)))
          (le_add_of_nonneg_left (Finset.sum_nonneg (s := Finset.univ) fun l _ => hBP_nn l)))
      dsimp only [X_cont, z_x, R_big]; linarith [hB_pos]
  have h2δ_lt : 2 * δ_in < δ_uc := by
    have : δ_in ≤ δ_uc / 4 := min_le_left _ _; linarith
  have hδ_lt : δ_in < δ_uc := by linarith [hδin_pos]
  have herr_uc := hδuc X_disc hXd_ball X_cont hXc_ball
    (fun c α β => lt_trans (hw0_close c α β) h2δ_lt)
    (fun i c α β => lt_trans (hdw_close i c α β) h2δ_lt)
    (fun lam => lt_trans (hP_close.1 lam) hδ_lt)
    (fun a lam => lt_trans (hP_close.2 a lam) hδ_lt)
  have heq_disc : algWaveRHSEval (Matrix.of (X_disc.1 0)) (fun c => Matrix.of (X_disc.1 c))
      (fun i c => Matrix.of (X_disc.2.1 i c)) X_disc.2.2.1 X_disc.2.2.2 c₀ μ₀ ν₀ =
      gridWaveRHS P_box (N_seq n) P s (w_seq n s) m_x c₀ μ₀ ν₀ := by
    have hm0 : Matrix.of (X_disc.1 0) = w_seq n s m_x 0 := by ext p q; rfl
    have hmc : (fun c => Matrix.of (X_disc.1 c)) = w_seq n s m_x := by funext c; ext p q; rfl
    rw [hm0, hmc]
    exact algWaveRHSEval_eq_contWaveRHS P z_m (w_seq n s m_x)
      (fun i c => Matrix.of (X_disc.2.1 i c)) c₀ μ₀ ν₀
  have heq_cont : algWaveRHSEval (Matrix.of (X_cont.1 0)) (fun c => Matrix.of (X_cont.1 c))
      (fun i c => Matrix.of (X_cont.2.1 i c)) X_cont.2.2.1 X_cont.2.2.2 c₀ μ₀ ν₀ =
      contWaveRHS P z_x (W₀ s x) (fun i => dW_sp i s x) c₀ μ₀ ν₀ := by
    have hm0 : Matrix.of (X_cont.1 0) = W₀ s x 0 := by ext p q; rfl
    have hmc : (fun c => Matrix.of (X_cont.1 c)) = W₀ s x := by funext c; ext p q; rfl
    have hmd : (fun i c => Matrix.of (X_cont.2.1 i c)) = fun i => dW_sp i s x := by
      funext i c; ext p q; rfl
    rw [hm0, hmc, hmd]
    exact algWaveRHSEval_eq_contWaveRHS P z_x (W₀ s x) (fun i => dW_sp i s x) c₀ μ₀ ν₀
  rw [heq_disc, heq_cont] at herr_uc
  have htri_fin := abs_add_le
    (trilinearInterp3 P_box (N_seq n)
      (fun m => gridWaveRHS P_box (N_seq n) P s (w_seq n s) m c₀ μ₀ ν₀) x -
      gridWaveRHS P_box (N_seq n) P s (w_seq n s) m_x c₀ μ₀ ν₀)
    (gridWaveRHS P_box (N_seq n) P s (w_seq n s) m_x c₀ μ₀ ν₀ -
      contWaveRHS P z_x (W₀ s x) (fun i => dW_sp i s x) c₀ μ₀ ν₀)
  rw [sub_add_sub_cancel] at htri_fin
  linarith


/-- Algebraic recovery of `p = ∂_0 g`, `q_i = ∂_{i+1} g`, and `reducedRicci4 g P = 0` on the open
slab `U_slab = {z | z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)}` from a `C^∞` solution `W_cont` of the continuum
first-order reduced wave system matching `(g_bar, ∂_0 g_bar, ∂_{i+1} g_bar)` on `{z 0 = s₀}`. -/
private lemma reduced_ricci_zero_of_cont_wave_ode {s₀ δ : ℝ} (hδ_pos : 0 < δ)
    {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    {W_cont : SpacetimePt4 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ}
    (hW_cd : ∀ (c : Fin 5) (μ ν : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => W_cont z c μ ν)
        {z : SpacetimePt4 | z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)})
    (hW_sym : ∀ z ∈ {z : SpacetimePt4 | z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)},
      ∀ c : Fin 5, (W_cont z c).IsSymm)
    (hW_near : ∀ z ∈ {z : SpacetimePt4 | z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)},
      matL1Norm4 (W_cont z 0 - etaMat4) ≤ 1 / 10)
    (hW_ode : ∀ z ∈ {z : SpacetimePt4 | z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)},
      ∀ (c : Fin 5) (μ ν : Fin 4),
        pderivE4 0 (fun w => W_cont w c μ ν) z =
          contWaveRHS P z (W_cont z)
            (fun i d => Matrix.of fun α β => pderivE4 (spatialIdx4 i) (fun w => W_cont w d α β) z)
            c μ ν)
    (hW_q_init : ∀ (x : Vec3) (i : Fin 3) (μ ν : Fin 4),
      W_cont (mkSpacetimePt4 s₀ x) ⟨i.val + 2, by omega⟩ μ ν =
        pderivE4 (spatialIdx4 i) (fun w => W_cont w 0 μ ν) (mkSpacetimePt4 s₀ x)) :
    let U_slab : Set SpacetimePt4 := {z : SpacetimePt4 | z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)}
    let g : Sym2Field4 := fun z => W_cont z 0
    (∀ z ∈ U_slab, ∀ (μ ν : Fin 4), pderivE4 0 (fun w => g w μ ν) z = W_cont z 1 μ ν) ∧
    (∀ z ∈ U_slab, ∀ (i : Fin 3) (μ ν : Fin 4),
      pderivE4 (spatialIdx4 i) (fun w => g w μ ν) z = W_cont z ⟨i.val + 2, by omega⟩ μ ν) ∧
    (∀ z ∈ U_slab, ∀ (α β : Fin 4), reducedRicci4 g P z α β = 0) := by
  intro U_slab g
  have hU_open : IsOpen U_slab := isOpen_Ioo.preimage (coordCLM4 0).continuous
  have hnear5 : ∀ z ∈ U_slab, matL1Norm4 (symPart4 (g z) - etaMat4) ≤ 1 / 5 := by
    intro z hz; rw [symPart4_eq_self (hW_sym z hz 0)]
    exact le_trans (hW_near z hz) (by norm_num)
  -- Multiply the continuum ODE on the left by `redWaveA0 (g z)`:
  have hA0_ode : ∀ z ∈ U_slab, ∀ (μ ν : Fin 4) (c : Fin 5),
      ((redWaveA0 (g z)).mulVec (fun d => pderivE4 0 (fun w => W_cont w d μ ν) z)) c =
        - (∑ k : Fin 3, ((redWaveAk (g z) k).mulVec
            (fun d => pderivE4 (spatialIdx4 k) (fun w => W_cont w d μ ν) z)) c) +
        redWaveNodeSource5 P z (W_cont z) c μ ν := by
    intro z hz μ ν c
    have hunit := (redWaveA0_posDef_and_quad_bounds (hnear5 z hz)).2.2
    have hvec : (fun d => pderivE4 0 (fun w => W_cont w d μ ν) z) =
        (redWaveA0 (g z))⁻¹.mulVec
          ((fun e => - ∑ k : Fin 3, ((redWaveAk (g z) k).mulVec
              (fun d => pderivE4 (spatialIdx4 k) (fun w => W_cont w d μ ν) z)) e) +
           (fun e => redWaveNodeSource5 P z (W_cont z) e μ ν)) := by
      funext d; rw [hW_ode z hz d μ ν]
      dsimp only [contWaveRHS, Matrix.of_apply, g]
      rw [Matrix.mulVec_add, Pi.add_apply]
      congr 1
      have hneg : (fun e => - ∑ k : Fin 3, ((redWaveAk (W_cont z 0) k).mulVec
          (fun d' => pderivE4 (spatialIdx4 k) (fun w => W_cont w d' μ ν) z)) e) =
          - ∑ k : Fin 3, (redWaveAk (W_cont z 0) k).mulVec
              (fun d' => pderivE4 (spatialIdx4 k) (fun w => W_cont w d' μ ν) z) := by
        ext e; simp
      rw [hneg, Matrix.mulVec_neg, Pi.neg_apply]; congr 1
      simp only [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
    have hmul := congrFun (congrArg (redWaveA0 (g z)).mulVec hvec) c
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] at hmul
    exact hmul
  -- 1. Row `0`: `∂_0 g = W_cont z 1`:
  have hp_eq : ∀ z ∈ U_slab, ∀ (μ ν : Fin 4),
      pderivE4 0 (fun w => g w μ ν) z = W_cont z 1 μ ν := by
    intro z hz μ ν
    have h0 := hA0_ode z hz μ ν 0
    dsimp only [redWaveA0, redWaveAk, redWaveNodeSource5, Matrix.mulVec, dotProduct,
      Matrix.of_apply, g] at h0
    simp only [Fin.sum_univ_five, Fin.sum_univ_three] at h0
    rw [symPart4_eq_self (hW_sym z hz 1)] at h0
    simp at h0; linarith
  -- 2. Rows `2 + i` (`i : Fin 3`): `∂_0 (q_i - ∂_{i+1} g) = 0`, hence `q_i = ∂_{i+1} g`:
  have hq_deriv0 : ∀ z ∈ U_slab, ∀ (i : Fin 3) (μ ν : Fin 4),
      pderivE4 0 (fun w => W_cont w ⟨i.val + 2, by omega⟩ μ ν -
        pderivE4 (spatialIdx4 i) (fun q => g q μ ν) w) z = 0 := by
    intro z hz μ_i μ ν
    -- Let `v j := ∂_0 (q_j - ∂_{j+1} g)` for `j : Fin 3`:
    let v : Fin 3 → ℝ := fun j =>
      pderivE4 0 (fun w => W_cont w ⟨j.val + 2, by omega⟩ μ ν) z -
      pderivE4 (spatialIdx4 j) (fun w => W_cont w 1 μ ν) z
    have hrow : ∀ i : Fin 3,
        ∑ j : Fin 3, (symPart4 (g z))⁻¹ (spatialIdx4 i) (spatialIdx4 j) * v j = 0 := by
      intro i
      have hc := hA0_ode z hz μ ν ⟨i.val + 2, by omega⟩
      dsimp only [redWaveA0, redWaveAk, redWaveNodeSource5, Matrix.mulVec, dotProduct,
        Matrix.of_apply] at hc
      have hic : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hic with rfl | rfl | rfl <;>
        (dsimp only [v]; simp only [Fin.sum_univ_five, Fin.sum_univ_three] at hc ⊢;
         norm_num at hc ⊢; linarith [hc])
    let V5 : Fin 5 → ℝ := fun c =>
      if hc : 2 ≤ c.val then v ⟨c.val - 2, by omega⟩ else 0
    have hV0 : V5 0 = 0 := rfl
    have hV1 : V5 1 = 0 := rfl
    have hV2 : V5 2 = v 0 := rfl
    have hV3 : V5 3 = v 1 := rfl
    have hV4 : V5 4 = v 2 := rfl
    have hquad0 : dotProduct V5 ((redWaveA0 (g z)).mulVec V5) = 0 := by
      dsimp only [dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_five, hV0, hV1, hV2, hV3, hV4, zero_mul, mul_zero, zero_add]
      have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2
      simp only [Fin.sum_univ_three] at r0 r1 r2
      dsimp only [redWaveA0, Matrix.of_apply]
      have a22 : (2 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 1 ∧ 2 ≤ (2 : Fin 5).val := by decide
      have a33 : (3 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 1 ∧ 2 ≤ (3 : Fin 5).val := by decide
      have a44 : (4 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 1 ∧ 2 ≤ (4 : Fin 5).val := by decide
      simp only [a22.1, a22.2.1, a22.2.2, a33.1, a33.2.1, a33.2.2, a44.1, a44.2.1, a44.2.2,
        false_and, ↓reduceIte, ↓reduceDIte]
      have f0 : (⟨(2 : Fin 5).val - 2, by omega⟩ : Fin 3) = 0 := rfl
      have f1 : (⟨(3 : Fin 5).val - 2, by omega⟩ : Fin 3) = 1 := rfl
      have f2 : (⟨(4 : Fin 5).val - 2, by omega⟩ : Fin 3) = 2 := rfl
      rw [f0, f1, f2]
      rw [r0, r1, r2]; ring
    have hpos := (redWaveA0_posDef_and_quad_bounds (hnear5 z hz)).1 V5
    rw [hquad0] at hpos
    have hv_zero : v μ_i = 0 := by
      have hsq : (V5 ⟨μ_i.val + 2, by omega⟩) ^ 2 ≤ 0 := by
        have h1 := Finset.single_le_sum (f := fun c : Fin 5 => (V5 c) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨μ_i.val + 2, by omega⟩)
        linarith [hpos.1]
      have h0 : V5 ⟨μ_i.val + 2, by omega⟩ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      dsimp only [V5] at h0
      have hge : 2 ≤ (⟨μ_i.val + 2, by omega⟩ : Fin 5).val := by dsimp; omega
      simp only [hge, ↓reduceDIte] at h0
      have hsub : (⟨(⟨μ_i.val + 2, by omega⟩ : Fin 5).val - 2, by omega⟩ : Fin 3) = μ_i := by
        ext; dsimp; omega
      rwa [hsub] at h0
    -- Commute `∂_{μ_i + 1} (W_cont · 1 μ ν) = ∂_{μ_i + 1} (∂_0 g) = ∂_0 (∂_{μ_i + 1} g)`:
    have hcomm1 : pderivE4 (spatialIdx4 μ_i) (fun w => W_cont w 1 μ ν) z =
        pderivE4 (spatialIdx4 μ_i) (pderivE4 0 (fun w => g w μ ν)) z := by
      refine pderivE4_eq_of_eventuallyEq (spatialIdx4 μ_i) ?_
      filter_upwards [hU_open.mem_nhds hz] with w hw using (hp_eq w hw μ ν).symm
    have hg2 : ContDiffOn ℝ (2 : ℕ) (fun w => g w μ ν) U_slab :=
      (hW_cd 0 μ ν).of_le (by simp)
    have hcomm2 : pderivE4 (spatialIdx4 μ_i) (pderivE4 0 (fun w => g w μ ν)) z =
        pderivE4 0 (pderivE4 (spatialIdx4 μ_i) (fun w => g w μ ν)) z :=
      pderivE4_comm (hg2.contDiffAt (hU_open.mem_nhds hz)) (spatialIdx4 μ_i) 0
    have hd1 : DifferentiableAt ℝ (fun w => W_cont w ⟨μ_i.val + 2, by omega⟩ μ ν) z :=
      differentiableAt_of_contDiffOn hU_open le_rfl ((hW_cd _ μ ν).of_le (by simp)) hz
    have hd2 : DifferentiableAt ℝ (pderivE4 (spatialIdx4 μ_i) (fun w => g w μ ν)) z :=
      differentiableAt_of_contDiffOn hU_open le_rfl
        (contDiffOn_pderivE4 hU_open (n := 1) hg2 (spatialIdx4 μ_i)) hz
    rw [pderivE4_sub hd1 hd2 0, ← hcomm2, ← hcomm1]
    exact hv_zero
  have hq_eq : ∀ z ∈ U_slab, ∀ (i : Fin 3) (μ ν : Fin 4),
      pderivE4 (spatialIdx4 i) (fun w => g w μ ν) z = W_cont z ⟨i.val + 2, by omega⟩ μ ν := by
    intro z hz i μ ν
    let x := spatialPart4 z
    let s := z 0
    have hs_in : s ∈ Ioo (s₀ - δ) (s₀ + δ) := hz
    have hs₀_in : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
    let D_fn : SpacetimePt4 → ℝ := fun w =>
      W_cont w ⟨i.val + 2, by omega⟩ μ ν - pderivE4 (spatialIdx4 i) (fun q => g q μ ν) w
    have hD_cd : ContDiffOn ℝ (1 : ℕ) D_fn U_slab :=
      ((hW_cd _ μ ν).of_le (by simp)).sub
        (contDiffOn_pderivE4 hU_open (n := 1) ((hW_cd 0 μ ν).of_le (by simp)) (spatialIdx4 i))
    let φ_t : ℝ → ℝ := fun t => D_fn (mkSpacetimePt4 t x)
    have hφ_d : ∀ t ∈ Set.uIcc s₀ s, HasDerivAt φ_t 0 t := by
      intro t ht
      have ht_in : t ∈ Ioo (s₀ - δ) (s₀ + δ) := by
        rcases le_total s₀ s with hle | hge
        · rw [Set.uIcc_of_le hle] at ht
          exact ⟨lt_of_lt_of_le hs₀_in.1 ht.1, lt_of_le_of_lt ht.2 hs_in.2⟩
        · rw [Set.uIcc_of_ge hge] at ht
          exact ⟨lt_of_lt_of_le hs_in.1 ht.1, lt_of_le_of_lt ht.2 hs₀_in.2⟩
      have hzt_U : mkSpacetimePt4 t x ∈ U_slab := by
        show (mkSpacetimePt4 t x) 0 ∈ Ioo (s₀ - δ) (s₀ + δ)
        rw [mkSpacetimePt4_zero]; exact ht_in
      have hd_raw := hasDerivAt_pderivE4_dir hU_open hD_cd hzt_U 0
      rw [hq_deriv0 _ hzt_U i μ ν] at hd_raw
      have hpt : mkSpacetimePt4 t x = mkSpacetimePt4 0 x + t • basisE4 0 := by
        ext α; fin_cases α <;> simp [mkSpacetimePt4, basisE4]
      rw [hpt] at hd_raw
      have hc := hasDerivAt_line_shift4 hd_raw
      refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only [φ_t]; congr 1
      ext α; fin_cases α <;> simp [mkSpacetimePt4, basisE4]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ_t) (f' := fun _ => 0) (C := 0) (s := Set.uIcc s₀ s)
      (fun t ht => (hφ_d t ht).hasDerivWithinAt)
      (fun _ _ => by simp)
      (convex_uIcc s₀ s) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, zero_mul] at hmv
    have hdiff0 : φ_t s - φ_t s₀ = 0 := abs_nonpos_iff.mp hmv
    have hs₀_zero : φ_t s₀ = 0 := by
      dsimp only [φ_t, D_fn, g]; linarith [hW_q_init x i μ ν]
    have hzx : mkSpacetimePt4 s x = z := mkSpacetimePt4_zero_spatialPart4 z
    have hs_zero : D_fn z = 0 := by rw [← hzx]; change φ_t s = 0; linarith
    dsimp only [D_fn] at hs_zero
    linarith
  -- 3. Row `1`: `reducedRicci4 g P z α β = 0`:
  refine ⟨hp_eq, hq_eq, fun z hz α β => ?_⟩
  have h1 := hA0_ode z hz α β 1
  dsimp only [redWaveA0, redWaveAk, redWaveNodeSource5, Matrix.mulVec, dotProduct,
    Matrix.of_apply] at h1
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, ↓reduceIte] at h1
  have hsym_g : ∀ q ∈ U_slab, (g q).IsSymm := fun q hq => hW_sym q hq 0
  have hdet_g : ∀ q ∈ U_slab, IsUnit (g q).det := by
    intro q hq
    have h := (near_etaMat4_invertible_and_inv_bound (hnear5 q hq)).1
    rwa [symPart4_eq_self (hsym_g q hq)] at h
  have hsym_self : symPart4 (g z) = g z := symPart4_eq_self (hsym_g z hz)
  rw [hsym_self] at h1
  -- Rewrite `dGFromNode5 (W_cont z)` to `fun a => Matrix.of fun μ ν => pderivE4 a (g · μ ν) z`:
  have hdG_eq : dGFromNode5 (W_cont z) =
      fun a => Matrix.of fun μ ν => pderivE4 a (fun w => g w μ ν) z := by
    funext a
    by_cases ha0 : a = 0
    · subst ha0
      dsimp only [dGFromNode5, ↓reduceDIte]
      rw [symPart4_eq_self (hW_sym z hz 1)]
      ext μ ν; exact (hp_eq z hz μ ν).symm
    · dsimp only [dGFromNode5]
      simp only [ha0, ↓reduceDIte]
      rw [symPart4_eq_self (hW_sym z hz (qSlotIdx5 ⟨a.val - 1, by omega⟩))]
      ext μ ν
      have hsp : spatialIdx4 ⟨a.val - 1, by omega⟩ = a := by ext; dsimp [spatialIdx4]; omega
      dsimp only [qSlotIdx5]
      rw [← hq_eq z hz ⟨a.val - 1, by omega⟩ μ ν, hsp]; rfl
  rw [hdG_eq] at h1
  -- Rewrite second derivatives via `hp_eq`, `hq_eq`, and `pderivE4_comm`:
  have hdp0 : pderivE4 0 (fun w => W_cont w 1 α β) z =
      pderivE4 0 (pderivE4 0 (fun w => g w α β)) z :=
    pderivE4_eq_of_eventuallyEq 0
      (by filter_upwards [hU_open.mem_nhds hz] with w hw using (hp_eq w hw α β).symm)
  have hdp_sp : ∀ k : Fin 3,
      pderivE4 (spatialIdx4 k) (fun w => W_cont w 1 α β) z =
        pderivE4 (spatialIdx4 k) (pderivE4 0 (fun w => g w α β)) z :=
    fun k => pderivE4_eq_of_eventuallyEq (spatialIdx4 k)
      (by filter_upwards [hU_open.mem_nhds hz] with w hw using (hp_eq w hw α β).symm)
  have hdq_sp : ∀ k j : Fin 3,
      pderivE4 (spatialIdx4 k) (fun w => W_cont w ⟨j.val + 2, by omega⟩ α β) z =
        pderivE4 (spatialIdx4 k) (pderivE4 (spatialIdx4 j) (fun w => g w α β)) z :=
    fun k j => pderivE4_eq_of_eventuallyEq (spatialIdx4 k)
      (by filter_upwards [hU_open.mem_nhds hz] with w hw using (hq_eq w hw j α β).symm)
  have hc2 : (⟨(2 : Fin 5).val - 2, by omega⟩ : Fin 3) = 0 := rfl
  have hc3 : (⟨(3 : Fin 5).val - 2, by omega⟩ : Fin 3) = 1 := rfl
  have hc4 : (⟨(4 : Fin 5).val - 2, by omega⟩ : Fin 3) = 2 := rfl
  have hn2 : (⟨(0 : Fin 3).val + 2, by omega⟩ : Fin 5) = 2 := rfl
  have hn3 : (⟨(1 : Fin 3).val + 2, by omega⟩ : Fin 5) = 3 := rfl
  have hn4 : (⟨(2 : Fin 3).val + 2, by omega⟩ : Fin 5) = 4 := rfl
  have hd2_0 := hdq_sp 0 0; have hd2_1 := hdq_sp 1 0; have hd2_2 := hdq_sp 2 0
  have hd3_0 := hdq_sp 0 1; have hd3_1 := hdq_sp 1 1; have hd3_2 := hdq_sp 2 1
  have hd4_0 := hdq_sp 0 2; have hd4_1 := hdq_sp 1 2; have hd4_2 := hdq_sp 2 2
  rw [hn2] at hd2_0 hd2_1 hd2_2
  rw [hn3] at hd3_0 hd3_1 hd3_2
  rw [hn4] at hd4_0 hd4_1 hd4_2
  dsimp at h1
  rw [hdp0, hdp_sp 0, hdp_sp 1, hdp_sp 2,
    hd2_0, hd2_1, hd2_2, hd3_0, hd3_1, hd3_2, hd4_0, hd4_1, hd4_2] at h1
  have hGinv_sym : (g z)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hsym_g z hz).eq]
  have hg2_cd : ∀ a b : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun q => g q a b) U_slab :=
    fun a b => (hW_cd 0 a b).of_le (by simp)
  have hcomm_0k : ∀ k : Fin 3,
      pderivE4 0 (pderivE4 (spatialIdx4 k) (fun w => g w α β)) z =
        pderivE4 (spatialIdx4 k) (pderivE4 0 (fun w => g w α β)) z :=
    fun k => pderivE4_comm ((hg2_cd α β).contDiffAt (hU_open.mem_nhds hz)) 0 (spatialIdx4 k)
  have hred := reducedRicci4_eq_wave_plus_symLower hU_open hg2_cd hsym_g hdet_g
    (fun lam => ((hP_cd lam).contDiffOn).of_le (by simp)) hz α β
  dsimp only at hred
  rw [hred]
  have hwave_sum :
      ∑ μ : Fin 4, ∑ σ : Fin 4, (g z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (fun w => g w α β)) z =
      (g z)⁻¹ 0 0 * pderivE4 0 (pderivE4 0 (fun w => g w α β)) z +
      2 * ((g z)⁻¹ 0 (spatialIdx4 0) * pderivE4 (spatialIdx4 0) (pderivE4 0 (fun w => g w α β)) z +
           (g z)⁻¹ 0 (spatialIdx4 1) * pderivE4 (spatialIdx4 1) (pderivE4 0 (fun w => g w α β)) z +
           (g z)⁻¹ 0 (spatialIdx4 2) * pderivE4 (spatialIdx4 2) (pderivE4 0 (fun w => g w α β)) z) +
      ∑ k : Fin 3, ∑ j : Fin 3,
        (g z)⁻¹ (spatialIdx4 k) (spatialIdx4 j) *
          pderivE4 (spatialIdx4 k) (pderivE4 (spatialIdx4 j) (fun w => g w α β)) z := by
    have s1 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have s2 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have s3 : (3 : Fin 4) = spatialIdx4 2 := rfl
    simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    rw [s1, s2, s3, hcomm_0k 0, hcomm_0k 1, hcomm_0k 2,
      hGinv_sym.apply (spatialIdx4 0) 0,
      hGinv_sym.apply (spatialIdx4 1) 0,
      hGinv_sym.apply (spatialIdx4 2) 0]
    ring
  rw [hwave_sum]
  simp only [Fin.sum_univ_three] at h1 ⊢
  linarith [h1]


/-- Continuity in time `τ ∈ Icc a b` of each node of `gridWaveRHS P_box N P τ (w τ) m c μ ν`
along a `C^∞`-in-time discrete trajectory `w` staying `1/10`-near `etaMat4` and bounded in
`W^{3, ∞}_h`. -/
private lemma continuousAt_gridWaveRHS_time {P_box : ℝ}
    {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    {N : ℕ} [NeZero N] {a b B_sup : ℝ} (hB_pos : 0 < B_sup)
    {w : ℝ → GridWaveState N}
    (hw_sym : ∀ s m c, (w s m c).IsSymm)
    (hw_cd : ∀ m c α β, ContDiff ℝ (⊤ : ℕ∞) (fun s => w s m c α β))
    (hw_near : ∀ s ∈ Icc a b, ∀ m, matL1Norm4 (w s m 0 - etaMat4) ≤ 1 / 10)
    (hw_sup3 : ∀ s ∈ Icc a b, gridWaveStateSupSum (2 * P_box / (N : ℝ)) 3 (w s) ≤ B_sup)
    {τ : ℝ} (hτ : τ ∈ Icc a b) (m : Grid3 N) (c : Fin 5) (μ ν : Fin 4) :
    ContinuousAt (fun r => gridWaveRHS P_box N P r (w r) m c μ ν) τ := by
  let h : ℝ := 2 * P_box / (N : ℝ)
  let xm : Vec3 := gridPoint3 P_box N m
  have hn5 : matL1Norm4 (symPart4 (w τ m 0) - etaMat4) ≤ 1 / 5 := by
    rw [symPart4_eq_self (hw_sym τ m 0)]
    exact le_trans (hw_near τ hτ m) (by norm_num)
  let R_loc : ℝ := B_sup +
    (∑ l : Fin 4, |P (mkSpacetimePt4 τ xm) l| +
     ∑ p : Fin 4 × Fin 4, |pderivE4 p.1 (fun q => P q p.2) (mkSpacetimePt4 τ xm)|) + 2
  have hRloc_pos : 0 < R_loc := by
    dsimp only [R_loc]
    have h1 : 0 ≤ ∑ l : Fin 4, |P (mkSpacetimePt4 τ xm) l| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ p : Fin 4 × Fin 4, |pderivE4 p.1 (fun q => P q p.2) (mkSpacetimePt4 τ xm)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  rw [Metric.continuousAt_iff]
  intro η' hη'
  obtain ⟨δ_u, hδu_pos, hδu⟩ := exists_algWaveRHSEval_uniform_cont hRloc_pos c μ ν hη'
  let X_r : ℝ → WaveEvalTuple := fun r =>
    (fun c' α' β' => w r m c' α' β',
     fun i c' α' β' => gridCenDiff h i (fun n' => w r n' c' α' β') m,
     fun lam => P (mkSpacetimePt4 r xm) lam,
     fun a' lam => pderivE4 a' (fun q => P q lam) (mkSpacetimePt4 r xm))
  have hzm_cont : Continuous (fun r : ℝ => mkSpacetimePt4 r xm) := by
    dsimp only [mkSpacetimePt4]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun α' => ?_)
    by_cases hα' : α' = 0
    · subst hα'; simp only [↓reduceDIte]; exact continuous_id
    · simp only [hα', ↓reduceDIte]; exact continuous_const
  have hXr_cont : Continuous X_r := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
    · exact continuous_pi fun c' => continuous_pi fun α' => continuous_pi fun β' =>
        (hw_cd m c' α' β').continuous
    · exact continuous_pi fun i => continuous_pi fun c' =>
        continuous_pi fun α' => continuous_pi fun β' => by
          dsimp only [gridCenDiff]
          exact (((hw_cd _ c' α' β').continuous.sub (hw_cd _ c' α' β').continuous).div_const _)
    · exact continuous_pi fun lam => (hP_cd lam).continuous.comp hzm_cont
    · exact continuous_pi fun a' => continuous_pi fun lam =>
        (contDiffOn_univ.mp
          (contDiffOn_pderivE4_top isOpen_univ (hP_cd lam).contDiffOn a')).continuous.comp hzm_cont
  let δ_loc : ℝ := min δ_u (1 / 320)
  have hδloc_pos : 0 < δ_loc := lt_min hδu_pos (by norm_num)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hXr_cont.continuousAt δ_loc hδloc_pos
  obtain ⟨k_3, hk_3_ge, hw_sup_k3⟩ : ∃ k_3 : ℕ, 1 ≤ k_3 ∧ gridWaveStateSupSum h k_3 (w τ) ≤ B_sup :=
    ⟨3, by decide, hw_sup3 τ hτ⟩
  have hcomp_k3 : ∀ c' α' β', gridDiffSupNorm h k_3 (fun n' => w τ n' c' α' β') ≤ B_sup := fun c' α' β' =>
    le_trans
      (le_trans (Finset.single_le_sum (f := fun ν' => gridDiffSupNorm h k_3 (fun n' => w τ n' c' α' ν'))
        (fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ β'))
        (le_trans (Finset.single_le_sum (f := fun μ' => ∑ ν', gridDiffSupNorm h k_3 (fun n' => w τ n' c' μ' ν'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ α'))
          (Finset.single_le_sum (f := fun c'' => ∑ μ', ∑ ν', gridDiffSupNorm h k_3 (fun n' => w τ n' c'' μ' ν'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _)
            (Finset.mem_univ c'))))
      hw_sup_k3
  have hw_τ_le : ∀ c' α' β', |(X_r τ).1 c' α' β'| ≤ B_sup := fun c' α' β' =>
    le_trans (abs_le_gridSupNorm (fun n' => w τ n' c' α' β') m)
      (le_trans (Finset.single_le_sum
          (s := multiIndicesUpTo3 k_3) (a := ([] : List (Fin 3)))
          (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun n' => w τ n' c' α' β')))
          (fun _ _ => gridSupNorm_nonneg _)
          (mem_multiIndicesUpTo3_iff.mpr (show ([] : List (Fin 3)).length ≤ k_3 by simp)))
        (hcomp_k3 c' α' β'))
  have hdw_τ_le : ∀ i c' α' β', |(X_r τ).2.1 i c' α' β'| ≤ B_sup := by
    intro i c' α' β'
    have hce : (X_r τ).2.1 i c' α' β' =
        (1 / 2 : ℝ) * (gridFwdDiff h i (fun n' => w τ n' c' α' β') m +
          gridFwdDiff h i (fun n' => w τ n' c' α' β') (m - gridBasis3 N i)) := by
      dsimp only [X_r, gridCenDiff, gridFwdDiff]; rw [sub_add_cancel]; ring
    have hf1 : gridSupNorm (gridFwdDiff h i (fun n' => w τ n' c' α' β')) ≤ B_sup :=
      le_trans (Finset.single_le_sum
          (f := fun γ => gridSupNorm (gridIterFwdDiff h γ (fun n' => w τ n' c' α' β')))
          (fun _ _ => gridSupNorm_nonneg _)
          (mem_multiIndicesUpTo3_iff.mpr (show [i].length ≤ k_3 by simpa using hk_3_ge)))
        (hcomp_k3 c' α' β')
    rw [hce, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have ha := le_trans (abs_le_gridSupNorm _ m) hf1
    have hb := le_trans (abs_le_gridSupNorm _ (m - gridBasis3 N i)) hf1
    linarith [abs_add_le (gridFwdDiff h i (fun n' => w τ n' c' α' β') m)
      (gridFwdDiff h i (fun n' => w τ n' c' α' β') (m - gridBasis3 N i))]
  have hP_nn : 0 ≤ ∑ l : Fin 4, |P (mkSpacetimePt4 τ xm) l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdP_nn : 0 ≤ ∑ p : Fin 4 × Fin 4, |pderivE4 p.1 (fun q => P q p.2) (mkSpacetimePt4 τ xm)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨ρ, hρ_pos, fun r hr => ?_⟩
  have hd_Xr := hρ hr
  rw [dist_eq_norm, Prod.norm_def, Prod.norm_def, Prod.norm_def] at hd_Xr
  have hc1 : ∀ c' α' β', |(X_r r).1 c' α' β' - (X_r τ).1 c' α' β'| < δ_loc := fun c' α' β' => by
    have h1 := lt_of_le_of_lt (le_max_left _ _) hd_Xr
    simpa [Real.norm_eq_abs] using (pi_norm_lt_iff hδloc_pos).mp
      ((pi_norm_lt_iff hδloc_pos).mp ((pi_norm_lt_iff hδloc_pos).mp h1 c') α') β'
  have hc2 : ∀ i c' α' β', |(X_r r).2.1 i c' α' β' - (X_r τ).2.1 i c' α' β'| < δ_loc := fun i c' α' β' => by
    have h1 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hd_Xr
    simpa [Real.norm_eq_abs] using (pi_norm_lt_iff hδloc_pos).mp
      ((pi_norm_lt_iff hδloc_pos).mp ((pi_norm_lt_iff hδloc_pos).mp ((pi_norm_lt_iff hδloc_pos).mp h1 i) c') α') β'
  have hc3 : ∀ lam, |(X_r r).2.2.1 lam - (X_r τ).2.2.1 lam| < δ_loc := fun lam => by
    have h1 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd_Xr
    simpa [Real.norm_eq_abs] using (pi_norm_lt_iff hδloc_pos).mp h1 lam
  have hc4 : ∀ a' lam, |(X_r r).2.2.2 a' lam - (X_r τ).2.2.2 a' lam| < δ_loc := fun a' lam => by
    have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd_Xr
    simpa [Real.norm_eq_abs] using (pi_norm_lt_iff hδloc_pos).mp ((pi_norm_lt_iff hδloc_pos).mp h1 a') lam
  have hδ_320 : δ_loc ≤ 1 / 320 := min_le_right _ _
  have hXτ_in : X_r τ ∈ waveEvalBall R_loc :=
    ⟨hn5,
     fun c' α' β' => by dsimp only [R_loc]; linarith [hw_τ_le c' α' β'],
     fun i c' α' β' => by dsimp only [R_loc]; linarith [hdw_τ_le i c' α' β'],
     fun lam => by
       have h1 := Finset.single_le_sum (f := fun l : Fin 4 => |P (mkSpacetimePt4 τ xm) l|)
         (fun _ _ => abs_nonneg _) (Finset.mem_univ lam)
       dsimp only [X_r, R_loc]; linarith,
     fun a' lam => by
       have h1 := Finset.single_le_sum
         (f := fun p : Fin 4 × Fin 4 => |pderivE4 p.1 (fun q => P q p.2) (mkSpacetimePt4 τ xm)|)
         (fun _ _ => abs_nonneg _) (Finset.mem_univ (a', lam))
       dsimp only [X_r, R_loc]; linarith⟩
  have hXr_in : X_r r ∈ waveEvalBall R_loc := by
    refine ⟨?_, fun c' α' β' => ?_, fun i c' α' β' => ?_, fun lam => ?_, fun a' lam => ?_⟩
    · have hdiff : matL1Norm4 (symPart4 (Matrix.of ((X_r r).1 0)) - symPart4 (Matrix.of ((X_r τ).1 0))) ≤ 1 / 20 := by
        dsimp only [matL1Norm4, symPart4]
        calc ∑ α' : Fin 4, ∑ β' : Fin 4, |_ - _|
            ≤ ∑ _α' : Fin 4, ∑ _β' : Fin 4, (1 / 320 : ℝ) := by
              refine Finset.sum_le_sum fun α' _ => Finset.sum_le_sum fun β' _ => ?_
              dsimp only [Matrix.sub_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
                Matrix.transpose_apply, smul_eq_mul]
              have halg : (1 / 2 : ℝ) * ((X_r r).1 0 α' β' + (X_r r).1 0 β' α') -
                  (1 / 2 : ℝ) * ((X_r τ).1 0 α' β' + (X_r τ).1 0 β' α') =
                  (1 / 2 : ℝ) * (((X_r r).1 0 α' β' - (X_r τ).1 0 α' β') +
                    ((X_r r).1 0 β' α' - (X_r τ).1 0 β' α')) := by ring
              rw [halg, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
              linarith [(hc1 0 α' β').le, (hc1 0 β' α').le,
                abs_add_le ((X_r r).1 0 α' β' - (X_r τ).1 0 α' β') ((X_r r).1 0 β' α' - (X_r τ).1 0 β' α')]
          _ = 1 / 20 := by simp [Finset.sum_const, nsmul_eq_mul]; norm_num
      have hnear10 : matL1Norm4 (symPart4 (Matrix.of ((X_r τ).1 0)) - etaMat4) ≤ 1 / 10 := by
        have heq : Matrix.of ((X_r τ).1 0) = w τ m 0 := by ext p q; rfl
        rw [heq, symPart4_eq_self (hw_sym τ m 0)]; exact hw_near τ hτ m
      have htri_l1 : matL1Norm4 (symPart4 (Matrix.of ((X_r r).1 0)) - etaMat4) ≤
          matL1Norm4 (symPart4 (Matrix.of ((X_r r).1 0)) - symPart4 (Matrix.of ((X_r τ).1 0))) +
          matL1Norm4 (symPart4 (Matrix.of ((X_r τ).1 0)) - etaMat4) := by
        have heq : symPart4 (Matrix.of ((X_r r).1 0)) - etaMat4 =
            (symPart4 (Matrix.of ((X_r r).1 0)) - symPart4 (Matrix.of ((X_r τ).1 0))) +
            (symPart4 (Matrix.of ((X_r τ).1 0)) - etaMat4) := by ext p q; simp
        rw [heq]; exact matL1Norm4_add_le _ _
      linarith
    · have ht := abs_add_le ((X_r r).1 c' α' β' - (X_r τ).1 c' α' β') ((X_r τ).1 c' α' β')
      rw [sub_add_cancel] at ht
      dsimp only [R_loc]; linarith [hw_τ_le c' α' β', (hc1 c' α' β').le]
    · have ht := abs_add_le ((X_r r).2.1 i c' α' β' - (X_r τ).2.1 i c' α' β') ((X_r τ).2.1 i c' α' β')
      rw [sub_add_cancel] at ht
      dsimp only [R_loc]; linarith [hdw_τ_le i c' α' β', (hc2 i c' α' β').le]
    · have h1 := Finset.single_le_sum (f := fun l : Fin 4 => |P (mkSpacetimePt4 τ xm) l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ lam)
      have ht := abs_add_le ((X_r r).2.2.1 lam - (X_r τ).2.2.1 lam) ((X_r τ).2.2.1 lam)
      rw [sub_add_cancel] at ht
      dsimp only [X_r, R_loc] at ht ⊢; linarith [(hc3 lam).le]
    · have h1 := Finset.single_le_sum
        (f := fun p : Fin 4 × Fin 4 => |pderivE4 p.1 (fun q => P q p.2) (mkSpacetimePt4 τ xm)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (a', lam))
      have ht := abs_add_le ((X_r r).2.2.2 a' lam - (X_r τ).2.2.2 a' lam) ((X_r τ).2.2.2 a' lam)
      rw [sub_add_cancel] at ht
      dsimp only [X_r, R_loc] at ht ⊢; linarith [(hc4 a' lam).le]
  have hδ_le_u : δ_loc ≤ δ_u := min_le_left _ _
  have hu := hδu (X_r r) hXr_in (X_r τ) hXτ_in
    (fun c' α' β' => lt_of_lt_of_le (hc1 c' α' β') hδ_le_u)
    (fun i c' α' β' => lt_of_lt_of_le (hc2 i c' α' β') hδ_le_u)
    (fun lam => lt_of_lt_of_le (hc3 lam) hδ_le_u)
    (fun a' lam => lt_of_lt_of_le (hc4 a' lam) hδ_le_u)
  have heq_s : ∀ s' : ℝ,
      algWaveRHSEval (Matrix.of ((X_r s').1 0)) (fun c' => Matrix.of ((X_r s').1 c'))
        (fun i c' => Matrix.of ((X_r s').2.1 i c')) (X_r s').2.2.1 (X_r s').2.2.2 c μ ν =
      gridWaveRHS P_box N P s' (w s') m c μ ν := by
    intro s'
    have hm0 : Matrix.of ((X_r s').1 0) = w s' m 0 := by ext p q; rfl
    have hmc : (fun c' => Matrix.of ((X_r s').1 c')) = w s' m := by funext c'; ext p q; rfl
    rw [hm0, hmc]
    exact algWaveRHSEval_eq_contWaveRHS P (mkSpacetimePt4 s' xm) (w s' m)
      (fun i c' => Matrix.of ((X_r s').2.1 i c')) c μ ν
  rw [heq_s r, heq_s τ] at hu
  rwa [Real.dist_eq]

/-- Pointwise convergence of trilinear interpolation of grid samples of any `C^∞` `(2 * P_box)`-periodic
spacetime function `f` on slice `{z 0 = s₀}` with uniformly bounded first forward differences. -/
private lemma tendsto_trilinear_periodic_sample {P_box : ℝ} (hP_box : 0 < P_box)
    {f : SpacetimePt4 → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_per : ∀ (z : SpacetimePt4) (k : Fin 3),
      f (z + (2 * P_box) • basisE4 (spatialIdx4 k)) = f z)
    (s₀ : ℝ) (N_seq : ℕ → ℕ) [∀ n, NeZero (N_seq n)]
    (hh_tend : Tendsto (fun n : ℕ => 2 * P_box / (N_seq n : ℝ)) atTop (𝓝 0))
    {u_seq : ∀ n : ℕ, Grid3 (N_seq n) → ℝ}
    (hu_eq : ∀ (n : ℕ) (m : Grid3 (N_seq n)),
      u_seq n m = f (mkSpacetimePt4 s₀ (gridPoint3 P_box (N_seq n) m)))
    {B_d1 : ℝ} (hB_nn : 0 ≤ B_d1)
    (hu_d1 : ∀ (n : ℕ) (i : Fin 3),
      gridSupNorm (gridFwdDiff (2 * P_box / (N_seq n : ℝ)) i (u_seq n)) ≤ B_d1)
    (x : Vec3) :
    Tendsto (fun n : ℕ => trilinearInterp3 P_box (N_seq n) (u_seq n) x)
      atTop (𝓝 (f (mkSpacetimePt4 s₀ x))) := by
  let T₀ : ℝ := |s₀| + 1
  have hs₀_T : s₀ ∈ Icc (-T₀) T₀ :=
    ⟨by dsimp only [T₀]; linarith [neg_le_abs s₀], by dsimp only [T₀]; linarith [le_abs_self s₀]⟩
  obtain ⟨_, L_f, _, hLf_nn, _, hLf_lip⟩ :=
    exists_periodic_spacetime_bound_and_xlip hP_box T₀ hf_cd hf_per
  have hFx_per : ∀ (y : Vec3) (k : Fin 3),
      f (mkSpacetimePt4 s₀ (y + (2 * P_box) • basisVec3 k)) = f (mkSpacetimePt4 s₀ y) :=
    fun y k => by rw [mkSpacetimePt4_add_smul_spatial, hf_per]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_err : ℝ := 3 * B_d1 + 3 * L_f + 1
  have hC_pos : 0 < C_err := by dsimp only [C_err]; positivity
  have ht0 : Tendsto (fun n : ℕ => (2 * P_box / (N_seq n : ℝ)) * C_err) atTop (𝓝 0) := by
    simpa using hh_tend.mul_const C_err
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht0.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq]
  let h : ℝ := 2 * P_box / (N_seq n : ℝ)
  have hh_pos : 0 < h := div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos (N_seq n)))
  let m_x := floorGrid3 P_box (N_seq n) x
  have hfl := trilinearInterp3_sub_floorGrid3 hP_box (N_seq n) (u_seq n) x
  have hsum_le : ∑ i : Fin 3, gridSupNorm (gridFwdDiff h i (u_seq n)) ≤ 3 * B_d1 := by
    calc ∑ i : Fin 3, _ ≤ ∑ _i : Fin 3, B_d1 := Finset.sum_le_sum fun i _ => hu_d1 n i
      _ = 3 * B_d1 := by simp [Finset.sum_const, nsmul_eq_mul]
  have he1 : |trilinearInterp3 P_box (N_seq n) (u_seq n) x - u_seq n m_x| ≤ h * (3 * B_d1) :=
    le_trans hfl (mul_le_mul_of_nonneg_left hsum_le hh_pos.le)
  obtain ⟨x_near, hx_eq, hx_dist⟩ := periodic_gridPoint3_floorGrid3 hP_box (N_seq n) (F := fun y => f (mkSpacetimePt4 s₀ y)) hFx_per x
  have he2 : |u_seq n m_x - f (mkSpacetimePt4 s₀ x)| ≤ h * (3 * L_f) := by
    rw [hu_eq n m_x, hx_eq]
    have hl := hLf_lip s₀ hs₀_T x x_near
    rw [norm_sub_rev] at hx_dist
    have hm := le_trans hl (mul_le_mul_of_nonneg_left hx_dist hLf_nn)
    linarith
  have ht := abs_add_le
    (trilinearInterp3 P_box (N_seq n) (u_seq n) x - u_seq n m_x)
    (u_seq n m_x - f (mkSpacetimePt4 s₀ x))
  rw [sub_add_sub_cancel] at ht
  have htot : |trilinearInterp3 P_box (N_seq n) (u_seq n) x - f (mkSpacetimePt4 s₀ x)| ≤ h * C_err := by
    dsimp only [C_err]; nlinarith [hh_pos.le]
  exact lt_of_le_of_lt htot (hN₀ n hn)

/-- Integrated time ODE limit on `U_slab`: if `trilinearInterp3` of `w_seq n` and its first spatial
forward differences converge uniformly on `Icc (s₀ - δ) (s₀ + δ) × ℝ³` to `W₀` and `dW_sp`, then
`W₀` satisfies the directional time ODE `∂_0 W₀ = contWaveRHS P z W₀ dW_sp` at every point of the
open slab `{z | z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)}`. -/
private lemma contWave_time_deriv_of_subseq_limit {P_box : ℝ} (hP_box : 0 < P_box)
    {P : SpacetimePt4 → Fin 4 → ℝ}
    (hP_cd : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z lam))
    (hP_per : ∀ (z : SpacetimePt4) (i : Fin 3) (lam : Fin 4),
      P (z + (2 * P_box) • basisE4 (spatialIdx4 i)) lam = P z lam)
    {s₀ δ : ℝ} (hδ_pos : 0 < δ)
    (N_seq : ℕ → ℕ) [∀ n, NeZero (N_seq n)]
    (hh_tend : Tendsto (fun n : ℕ => 2 * P_box / (N_seq n : ℝ)) atTop (𝓝 0))
    (w_seq : ∀ n : ℕ, ℝ → GridWaveState (N_seq n))
    (hw_sym : ∀ n s m c, (w_seq n s m c).IsSymm)
    (hw_cd : ∀ n m c α β, ContDiff ℝ (⊤ : ℕ∞) (fun s => w_seq n s m c α β))
    (hw_near : ∀ n, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ m,
      matL1Norm4 (w_seq n s m 0 - etaMat4) ≤ 1 / 10)
    (hw_ode : ∀ n, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ m c α β,
      HasDerivAt (fun t => w_seq n t m c α β)
        (gridWaveRHS P_box (N_seq n) P s (w_seq n s) m c α β) s)
    {B_sup : ℝ} (hB_pos : 0 < B_sup)
    (hw_sup3 : ∀ n, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
      gridWaveStateSupSum (2 * P_box / (N_seq n : ℝ)) 3 (w_seq n s) ≤ B_sup)
    (W₀ : ℝ → Vec3 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
    (dW_sp : Fin 3 → ℝ → Vec3 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
    (hW₀_conv : ∀ (c : Fin 5) (μ ν : Fin 4) {ε : ℝ}, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ x : Vec3,
        |trilinearInterp3 P_box (N_seq n) (fun m => w_seq n s m c μ ν) x -
          W₀ s x c μ ν| < ε)
    (hdW_conv : ∀ (i : Fin 3) (c : Fin 5) (μ ν : Fin 4) {ε : ℝ}, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ x : Vec3,
        |trilinearInterp3 P_box (N_seq n)
          (gridFwdDiff (2 * P_box / (N_seq n : ℝ)) i (fun m => w_seq n s m c μ ν)) x -
          dW_sp i s x c μ ν| < ε)
    (c : Fin 5) (μ ν : Fin 4)
    {z : SpacetimePt4} (hz : z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)) :
    HasDerivAt (fun r : ℝ =>
        W₀ ((z + r • basisE4 0) 0) (spatialPart4 (z + r • basisE4 0)) c μ ν)
      (contWaveRHS P z (W₀ (z 0) (spatialPart4 z))
        (fun i => dW_sp i (z 0) (spatialPart4 z)) c μ ν) 0 := by
  let I_cl : Set ℝ := Icc (s₀ - δ) (s₀ + δ)
  let x : Vec3 := spatialPart4 z
  have hs_in : z 0 ∈ I_cl := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  let clampI : ℝ → ℝ := fun τ => max (s₀ - δ) (min (s₀ + δ) τ)
  have hclamp_cont : Continuous clampI :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ τ : ℝ, clampI τ ∈ I_cl :=
    fun τ => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_id : ∀ τ ∈ I_cl, clampI τ = τ := fun τ hτ => by
    dsimp only [clampI]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let fn_n : ℕ → ℝ → ℝ := fun n τ =>
    trilinearInterp3 P_box (N_seq n) (fun m => w_seq n τ m c μ ν) x
  let rhs_n : ℕ → ℝ → ℝ := fun n τ =>
    trilinearInterp3 P_box (N_seq n)
      (fun m => gridWaveRHS P_box (N_seq n) P τ (w_seq n τ) m c μ ν) x
  let rhs_lim : ℝ → ℝ := fun τ =>
    contWaveRHS P (mkSpacetimePt4 τ x) (W₀ τ x) (fun i => dW_sp i τ x) c μ ν
  have hrhs_unif : ∀ {ε : ℝ}, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ τ ∈ I_cl, |rhs_n n τ - rhs_lim τ| < ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := tendsto_uniform_trilinear_gridWaveRHS hP_box hP_cd hP_per
      N_seq hh_tend w_seq hw_sym hw_near hB_pos hw_sup3 W₀ dW_sp hW₀_conv hdW_conv c μ ν hε
    exact ⟨N₀, fun n hn τ hτ => hN₀ n hn τ hτ x⟩
  have hrhs_n_cl_cont : ∀ n : ℕ, Continuous (fun τ : ℝ => rhs_n n (clampI τ)) := by
    intro n
    have hcontOn : ContinuousOn (rhs_n n) I_cl := by
      intro τ hτ
      have h1d_ca : ∀ (G : ℝ → ZMod (N_seq n) → ℝ) (y : ℝ),
          (∀ j, ContinuousAt (fun r => G r j) τ) →
          ContinuousAt (fun r => interp1D P_box (N_seq n) (G r) y) τ := by
        intro G y hG; dsimp only [interp1D]
        exact ((hG _).const_mul _).add ((hG _).const_mul _)
      exact (h1d_ca _ (x 0) fun j₀ => h1d_ca _ (x 1) fun j₁ => h1d_ca _ (x 2) fun j₂ =>
        continuousAt_gridWaveRHS_time hP_cd hB_pos (hw_sym n) (hw_cd n) (hw_near n) (hw_sup3 n)
          hτ (mkGrid3 j₀ j₁ j₂) c μ ν).continuousWithinAt
    exact hcontOn.comp_continuous hclamp_cont hclamp_mem
  have hrhs_lim_cl_cont : Continuous (fun τ : ℝ => rhs_lim (clampI τ)) := by
    rw [Metric.continuous_iff]
    intro t₁ ε hε
    obtain ⟨N₀, hN₀⟩ := hrhs_unif (show 0 < ε / 3 by positivity)
    obtain ⟨ρ, hρ_pos, hρ⟩ :=
      Metric.continuousAt_iff.mp (hrhs_n_cl_cont N₀).continuousAt (ε / 3) (by positivity)
    refine ⟨ρ, hρ_pos, fun t₂ ht₂ => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN₀ N₀ le_rfl (clampI t₂) (hclamp_mem t₂)
    have h2 := hN₀ N₀ le_rfl (clampI t₁) (hclamp_mem t₁)
    have h3 := hρ ht₂; rw [Real.dist_eq] at h3
    rw [abs_sub_comm] at h1
    have ht_a := abs_add_le
      (rhs_lim (clampI t₂) - rhs_n N₀ (clampI t₂))
      ((rhs_n N₀ (clampI t₂) - rhs_n N₀ (clampI t₁)) +
        (rhs_n N₀ (clampI t₁) - rhs_lim (clampI t₁)))
    have ht_b := abs_add_le
      (rhs_n N₀ (clampI t₂) - rhs_n N₀ (clampI t₁))
      (rhs_n N₀ (clampI t₁) - rhs_lim (clampI t₁))
    have heq : (rhs_lim (clampI t₂) - rhs_n N₀ (clampI t₂)) +
        ((rhs_n N₀ (clampI t₂) - rhs_n N₀ (clampI t₁)) +
          (rhs_n N₀ (clampI t₁) - rhs_lim (clampI t₁))) =
        rhs_lim (clampI t₂) - rhs_lim (clampI t₁) := by ring
    rw [heq] at ht_a; linarith
  have hftc_time : ∀ t ∈ I_cl,
      W₀ t x c μ ν - W₀ (z 0) x c μ ν = ∫ u in (z 0)..t, rhs_lim (clampI u) := by
    intro t ht
    have huIcc_sub : Set.uIcc (z 0) t ⊆ I_cl :=
      (convex_Icc _ _).ordConnected.uIcc_subset hs_in ht
    apply eq_of_abs_sub_nonpos
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨N₁, hN₁⟩ := hW₀_conv c μ ν (show 0 < ε / 4 by positivity)
    obtain ⟨N₂, hN₂⟩ := hrhs_unif (show 0 < ε / (4 * (|t - z 0| + 1)) by positivity)
    let n := max N₁ N₂
    have hn1 : n ≥ N₁ := le_max_left _ _
    have hn2 : n ≥ N₂ := le_max_right _ _
    have hfn_ftc : ∫ u in (z 0)..t, rhs_n n (clampI u) = fn_n n t - fn_n n (z 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => by
          rw [hclamp_id u (huIcc_sub hu)]
          exact hasDerivAt_trilinearInterp3_time P_box (N_seq n)
            (fun m => hw_ode n u (huIcc_sub hu) m c μ ν) x)
        ((hrhs_n_cl_cont n).intervalIntegrable (z 0) t)
    have hint_diff :
        |(∫ u in (z 0)..t, rhs_n n (clampI u)) - (∫ u in (z 0)..t, rhs_lim (clampI u))| ≤ ε / 4 := by
      rw [← intervalIntegral.integral_sub (μ := volume)
        ((hrhs_n_cl_cont n).intervalIntegrable (z 0) t)
        (hrhs_lim_cl_cont.intervalIntegrable (z 0) t)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u => rhs_n n (clampI u) - rhs_lim (clampI u))
        (a := z 0) (b := t) (C := ε / (4 * (|t - z 0| + 1)))
        fun u _ => by
          rw [Real.norm_eq_abs]
          exact (hN₂ n hn2 (clampI u) (hclamp_mem u)).le
      rw [Real.norm_eq_abs] at hbd
      have hmul_le : (ε / (4 * (|t - z 0| + 1))) * |t - z 0| ≤ ε / 4 := by
        have hden : 0 < 4 * (|t - z 0| + 1) := by positivity
        have hm := mul_le_mul_of_nonneg_left (show |t - z 0| ≤ |t - z 0| + 1 by linarith)
          (by positivity : 0 ≤ ε / (4 * (|t - z 0| + 1)))
        have hr : (ε / (4 * (|t - z 0| + 1))) * (|t - z 0| + 1) = ε / 4 := by
          field_simp [hden.ne']
        rwa [hr] at hm
      exact le_trans hbd hmul_le
    have he_a := hN₁ n hn1 t ht x
    have he_b := hN₁ n hn1 (z 0) hs_in x
    rw [abs_sub_comm] at he_a he_b
    have hdecomp : (W₀ t x c μ ν - W₀ (z 0) x c μ ν) - (∫ u in (z 0)..t, rhs_lim (clampI u)) =
        (W₀ t x c μ ν - fn_n n t) - (W₀ (z 0) x c μ ν - fn_n n (z 0)) +
        ((∫ u in (z 0)..t, rhs_n n (clampI u)) - (∫ u in (z 0)..t, rhs_lim (clampI u))) := by
      rw [hfn_ftc]; ring
    rw [hdecomp]
    have ht1 := abs_add_le
      ((W₀ t x c μ ν - fn_n n t) - (W₀ (z 0) x c μ ν - fn_n n (z 0)))
      ((∫ u in (z 0)..t, rhs_n n (clampI u)) - (∫ u in (z 0)..t, rhs_lim (clampI u)))
    have ht2 := abs_add_le (W₀ t x c μ ν - fn_n n t) (-(W₀ (z 0) x c μ ν - fn_n n (z 0)))
    rw [← sub_eq_add_neg, abs_neg] at ht2
    linarith
  have hd_int := intervalIntegral.integral_hasDerivAt_right
    (hrhs_lim_cl_cont.intervalIntegrable (z 0) (z 0))
    (hrhs_lim_cl_cont.stronglyMeasurableAtFilter volume (𝓝 (z 0)))
    hrhs_lim_cl_cont.continuousAt
  have hd_tr : HasDerivAt (fun r : ℝ => z 0 + r) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0)
  have hd_comp : HasDerivAt (fun r : ℝ => W₀ (z 0) x c μ ν + ∫ u in (z 0)..(z 0 + r), rhs_lim (clampI u))
      (rhs_lim (clampI (z 0))) 0 := by
    have hd_int' : HasDerivAt (fun u : ℝ => ∫ v in (z 0)..u, rhs_lim (clampI v))
        (rhs_lim (clampI (z 0))) (z 0 + 0) := by
      rw [add_zero]; exact hd_int
    have hc := hd_int'.comp 0 hd_tr
    rw [mul_one] at hc
    simpa using hc.const_add (W₀ (z 0) x c μ ν)
  have hval_z : rhs_lim (clampI (z 0)) =
      contWaveRHS P z (W₀ (z 0) x) (fun i => dW_sp i (z 0) x) c μ ν := by
    rw [hclamp_id (z 0) hs_in]
    dsimp only [rhs_lim]
    rw [mkSpacetimePt4_zero_spatialPart4 z]
  rw [hval_z] at hd_comp
  refine hd_comp.congr_of_eventuallyEq ?_
  have hopen : IsOpen {r : ℝ | z 0 + r ∈ Ioo (s₀ - δ) (s₀ + δ)} :=
    isOpen_Ioo.preimage (continuous_const.add continuous_id)
  have h0_mem : (0 : ℝ) ∈ {r : ℝ | z 0 + r ∈ Ioo (s₀ - δ) (s₀ + δ)} := by
    change z 0 + 0 ∈ Ioo (s₀ - δ) (s₀ + δ); rwa [add_zero]
  filter_upwards [hopen.mem_nhds h0_mem] with r hr
  have hr_I : z 0 + r ∈ I_cl := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
  have hzr0 : (z + r • basisE4 0) 0 = z 0 + r := by simp [basisE4]
  have hzrx : spatialPart4 (z + r • basisE4 0) = x := by
    ext j; simp [spatialPart4, basisE4, x]
  rw [hzr0, hzrx, ← hftc_time (z 0 + r) hr_I]
  ring

/-- **Stage IIIb Packaging Structure (`PeriodicReducedWaveData4`)**:
Smooth (`C^∞`) `(2 * D.P_box)`-spatially periodic Lorentzian solution `g` of the prescribed-gauge
reduced Einstein wave equation `reducedRicci4 g (prescribedGaugeVec4 D.g_bar) = 0` on an open
spacetime slab `U_slab = {z | z 0 ∈ Ioo (s₀ - δ_life) (s₀ + δ_life)}` containing **both** the
initial data slice `{z 0 = s₀}` (`s₀ < 0`) and the synchronous tip slice `{z 0 = 0}` (`0 ∈ U_slab`),
constructed purely from finite-dimensional discrete periodic ODEs and Arzelà–Ascoli compactness! -/
structure PeriodicReducedWaveData4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R Λ : ℝ) (Φ : SpacetimePt4 → M)
    (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) where
  δ_life : ℝ
  s₀ : ℝ
  hδ_pos : 0 < δ_life
  hδ_le_ru : δ_life ≤ D.r_u / 4
  hs₀_neg : s₀ < 0
  hs₀_ge_half_δ : - (δ_life / 2) ≤ s₀
  hs₀_ge_ru : - (D.r_u / 4) ≤ s₀
  U_slab : Set SpacetimePt4
  hU_slab_def : U_slab = {z : SpacetimePt4 | z 0 ∈ Ioo (s₀ - δ_life) (s₀ + δ_life)}
  hU_slab_open : IsOpen U_slab
  hs₀_mem : ∀ x : Vec3, mkSpacetimePt4 s₀ x ∈ U_slab
  htip_mem : ∀ x : Vec3, mkSpacetimePt4 0 x ∈ U_slab
  g : Sym2Field4
  hg_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U_slab
  hg_lorentz : IsLorentzianMetric4 g U_slab
  hg_near_mink : ∀ z ∈ U_slab, matL1Norm4 (g z - etaMat4) ≤ 1 / 10
  hg_per : ∀ (z : SpacetimePt4) (k : Fin 3),
    g (z + (2 * D.P_box) • basisE4 (spatialIdx4 k)) = g z
  hg_init : ∀ x : Vec3, g (mkSpacetimePt4 s₀ x) = D.g_bar (mkSpacetimePt4 s₀ x)
  hdg_init : ∀ (x : Vec3) (a μ ν : Fin 4),
    pderivE4 a (fun w => g w μ ν) (mkSpacetimePt4 s₀ x) =
      pderivE4 a (fun w => D.g_bar w μ ν) (mkSpacetimePt4 s₀ x)
  hg_reduced_ricci : ∀ z ∈ U_slab, ∀ α β : Fin 4,
    reducedRicci4 g (prescribedGaugeVec4 D.g_bar) z α β = 0

/-- Direct component projection from `gridWaveStateSupSum h k w` to any iterated forward difference
of order `α.length ≤ k`, avoiding nested metavariable unification. -/
private lemma gridIterFwdDiff_le_stateSupSum {N : ℕ} [NeZero N] (h : ℝ)
    {α : List (Fin 3)} {k : ℕ} (hα : α.length ≤ k)
    (w : GridWaveState N) (c : Fin 5) (μ ν : Fin 4) :
    gridSupNorm (gridIterFwdDiff h α (fun m => w m c μ ν)) ≤ gridWaveStateSupSum h k w := by
  have h1 : gridSupNorm (gridIterFwdDiff h α (fun m => w m c μ ν)) ≤
      gridDiffSupNorm h k (fun m => w m c μ ν) :=
    Finset.single_le_sum (s := multiIndicesUpTo3 k) (a := α)
      (f := fun β => gridSupNorm (gridIterFwdDiff h β (fun m => w m c μ ν)))
      (fun _ _ => gridSupNorm_nonneg _) (mem_multiIndicesUpTo3_iff.mpr hα)
  have h2 : gridDiffSupNorm h k (fun m => w m c μ ν) ≤
      ∑ ν' : Fin 4, gridDiffSupNorm h k (fun m => w m c μ ν') :=
    Finset.single_le_sum (s := Finset.univ) (a := ν)
      (f := fun ν' => gridDiffSupNorm h k (fun m => w m c μ ν'))
      (fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ ν)
  have h3 : (∑ ν' : Fin 4, gridDiffSupNorm h k (fun m => w m c μ ν')) ≤
      ∑ μ' : Fin 4, ∑ ν' : Fin 4, gridDiffSupNorm h k (fun m => w m c μ' ν') :=
    Finset.single_le_sum (s := Finset.univ) (a := μ)
      (f := fun μ' => ∑ ν' : Fin 4, gridDiffSupNorm h k (fun m => w m c μ' ν'))
      (fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ μ)
  have h4 : (∑ μ' : Fin 4, ∑ ν' : Fin 4, gridDiffSupNorm h k (fun m => w m c μ' ν')) ≤
      gridWaveStateSupSum h k w :=
    Finset.single_le_sum (s := Finset.univ) (a := c)
      (f := fun c' => ∑ μ' : Fin 4, ∑ ν' : Fin 4, gridDiffSupNorm h k (fun m => w m c' μ' ν'))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ c)
  exact le_trans h1 (le_trans h2 (le_trans h3 h4))

/-- Spatial directional differentiability and `SpatialJetSmooth` of all orders on the open slab
`{z | z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)}` for a uniform subsequence limit `W_lim` of trilinearly
interpolated discrete forward differences. -/
private lemma spatial_jet_of_subseq_wave_lim {P_box s₀ δ : ℝ} (hP_pos : 0 < P_box)
    {N_sub : ℕ → ℕ} [∀ n, NeZero (N_sub n)]
    (hh_tend : Tendsto (fun n : ℕ => 2 * P_box / (N_sub n : ℝ)) atTop (𝓝 0))
    {w_sub : ∀ n : ℕ, ℝ → GridWaveState (N_sub n)}
    {B_sup_ord C_rhs_ord : ℕ → ℝ}
    (hBsup_pos : ∀ r : ℕ, 0 < B_sup_ord r)
    (hCrhs_nn : ∀ r : ℕ, 0 ≤ C_rhs_ord r)
    (hw_sup_sub : ∀ (r n : ℕ), ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
      gridWaveStateSupSum (2 * P_box / (N_sub n : ℝ)) r (w_sub n s) ≤ B_sup_ord r)
    (hsub_lip : ∀ (idx : List (Fin 3) × Fin 5 × Fin 4 × Fin 4) (n : ℕ),
      ∀ s₁ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ s₂ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ x₁ x₂ : Vec3,
        |trilinearInterp3 P_box (N_sub n)
            (gridIterFwdDiff (2 * P_box / (N_sub n : ℝ)) idx.1
              (fun m => w_sub n s₂ m idx.2.1 idx.2.2.1 idx.2.2.2)) x₂ -
          trilinearInterp3 P_box (N_sub n)
            (gridIterFwdDiff (2 * P_box / (N_sub n : ℝ)) idx.1
              (fun m => w_sub n s₁ m idx.2.1 idx.2.2.1 idx.2.2.2)) x₁| ≤
        C_rhs_ord idx.1.length * |s₂ - s₁| + (3 * B_sup_ord (idx.1.length + 1)) * ‖x₂ - x₁‖)
    {W_lim : (List (Fin 3) × Fin 5 × Fin 4 × Fin 4) → ℝ → Vec3 → ℝ}
    (hW_unif : ∀ (idx : List (Fin 3) × Fin 5 × Fin 4 × Fin 4) {ε : ℝ}, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ x : Vec3,
        |trilinearInterp3 P_box (N_sub n)
            (gridIterFwdDiff (2 * P_box / (N_sub n : ℝ)) idx.1
              (fun m => w_sub n s m idx.2.1 idx.2.2.1 idx.2.2.2)) x -
          W_lim idx s x| < ε)
    (hW_lip : ∀ (idx : List (Fin 3) × Fin 5 × Fin 4 × Fin 4),
      ∀ s₁ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ s₂ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ x₁ x₂ : Vec3,
        |W_lim idx s₂ x₂ - W_lim idx s₁ x₁| ≤
          C_rhs_ord idx.1.length * |s₂ - s₁| + (3 * B_sup_ord (idx.1.length + 1)) * ‖x₂ - x₁‖) :
    let U_slab : Set SpacetimePt4 := {z : SpacetimePt4 | z 0 ∈ Ioo (s₀ - δ) (s₀ + δ)}
    (∀ (α : List (Fin 3)) (c : Fin 5) (μ ν : Fin 4) (i : Fin 3), ∀ z ∈ U_slab,
      HasDerivAt (fun r : ℝ => W_lim (α, c, μ, ν) ((z + r • basisE4 (spatialIdx4 i)) 0)
        (spatialPart4 (z + r • basisE4 (spatialIdx4 i))))
        (W_lim (i :: α, c, μ, ν) (z 0) (spatialPart4 z)) 0) ∧
    (∀ (K : ℕ) (α : List (Fin 3)) (c : Fin 5) (μ ν : Fin 4),
      SpatialJetSmooth K U_slab (fun z => W_lim (α, c, μ, ν) (z 0) (spatialPart4 z))) := by
  intro U_slab
  let I_cl : Set ℝ := Icc (s₀ - δ) (s₀ + δ)
  let h_sub : ℕ → ℝ := fun n => 2 * P_box / (N_sub n : ℝ)
  have hh_sub_pos : ∀ n : ℕ, 0 < h_sub n :=
    fun n => div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos (N_sub n)))
  let interpS : (List (Fin 3) × Fin 5 × Fin 4 × Fin 4) → ℕ → ℝ → Vec3 → ℝ :=
    fun idx n s x => trilinearInterp3 P_box (N_sub n)
      (gridIterFwdDiff (h_sub n) idx.1 (fun m => w_sub n s m idx.2.1 idx.2.2.1 idx.2.2.2)) x
  have hU_sub_I : ∀ z ∈ U_slab, z 0 ∈ I_cl := fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  have hW_contOn : ∀ idx : List (Fin 3) × Fin 5 × Fin 4 × Fin 4,
      ContinuousOn (fun z : SpacetimePt4 => W_lim idx (z 0) (spatialPart4 z)) U_slab := by
    intro idx
    refine Metric.continuousOn_iff.mpr fun z hz ε hε => ?_
    let L_tot : ℝ := C_rhs_ord idx.1.length + 3 * B_sup_ord (idx.1.length + 1) + 1
    have hL_pos : 0 < L_tot := by
      dsimp only [L_tot]; linarith [hCrhs_nn idx.1.length, hBsup_pos (idx.1.length + 1)]
    refine ⟨ε / L_tot, div_pos hε hL_pos, fun w hw hzw => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hzw
    have hd0 : |w 0 - z 0| ≤ ‖w - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (w - z) 0
    have hdx : ‖spatialPart4 w - spatialPart4 z‖ ≤ ‖w - z‖ := by
      have hsp_ap : ∀ (u : SpacetimePt4) (i : Fin 3), spatialPart4 u i = u ⟨i.val + 1, by omega⟩ :=
        fun _ _ => rfl
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp only [Fin.sum_univ_three, Fin.sum_univ_four, PiLp.sub_apply, hsp_ap]
      have e1 : (⟨(0 : Fin 3).val + 1, by omega⟩ : Fin 4) = 1 := rfl
      have e2 : (⟨(1 : Fin 3).val + 1, by omega⟩ : Fin 4) = 2 := rfl
      have e3 : (⟨(2 : Fin 3).val + 1, by omega⟩ : Fin 4) = 3 := rfl
      rw [e1, e2, e3]; linarith [sq_nonneg ‖w 0 - z 0‖]
    have hlip := hW_lip idx (z 0) (hU_sub_I z hz) (w 0) (hU_sub_I w hw) (spatialPart4 z) (spatialPart4 w)
    have hm1 := mul_le_mul_of_nonneg_left hd0 (hCrhs_nn idx.1.length)
    have hm2 := mul_le_mul_of_nonneg_left hdx
      (show (0 : ℝ) ≤ 3 * B_sup_ord (idx.1.length + 1) by linarith [hBsup_pos (idx.1.length + 1)])
    have hle : |W_lim idx (w 0) (spatialPart4 w) - W_lim idx (z 0) (spatialPart4 z)| ≤
        (L_tot - 1) * ‖w - z‖ := by dsimp only [L_tot]; linarith
    have hlt : (L_tot - 1) * ‖w - z‖ < L_tot * (ε / L_tot) := by nlinarith [norm_nonneg (w - z)]
    have hr : L_tot * (ε / L_tot) = ε := by field_simp [hL_pos.ne']
    linarith
  have hW_sp_deriv : ∀ (α : List (Fin 3)) (c : Fin 5) (μ ν : Fin 4) (i : Fin 3),
      ∀ z ∈ U_slab,
        HasDerivAt (fun r : ℝ => W_lim (α, c, μ, ν) ((z + r • basisE4 (spatialIdx4 i)) 0)
          (spatialPart4 (z + r • basisE4 (spatialIdx4 i))))
          (W_lim (i :: α, c, μ, ν) (z 0) (spatialPart4 z)) 0 := by
    intro α c μ ν i z hz
    have hs_in : z 0 ∈ I_cl := hU_sub_I z hz
    let x := spatialPart4 z
    have hz_shift : ∀ r : ℝ,
        (z + r • basisE4 (spatialIdx4 i)) 0 = z 0 ∧
        spatialPart4 (z + r • basisE4 (spatialIdx4 i)) = x + r • basisVec3 i := by
      intro r
      refine ⟨by simp [basisE4, spatialIdx4], ?_⟩
      ext j
      have hsp_ap : ∀ (u : SpacetimePt4) (k : Fin 3), spatialPart4 u k = u (spatialIdx4 k) :=
        fun _ _ => rfl
      rw [hsp_ap]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, basisVec3_apply, basisE4, spatialIdx4]
      have hj_c : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      have hi_c : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hj_c with rfl | rfl | rfl <;> rcases hi_c with rfl | rfl | rfl <;> simp
    have hline_cont : ∀ (F : ℝ → Vec3 → ℝ) (L_x : ℝ), 0 < L_x →
        (∀ r₀ r₁ : ℝ, |F (z 0) (x + r₁ • basisVec3 i) - F (z 0) (x + r₀ • basisVec3 i)| ≤
          (L_x - 1) * |r₁ - r₀|) →
        Continuous (fun r : ℝ => F (z 0) (x + r • basisVec3 i)) := by
      intro F L_x hLx hlip_r
      rw [Metric.continuous_iff]
      intro r₀ ε hε
      refine ⟨ε / L_x, div_pos hε hLx, fun r₁ hr₁ => ?_⟩
      rw [Real.dist_eq] at hr₁ ⊢
      have hl := hlip_r r₀ r₁
      have hlt : (L_x - 1) * |r₁ - r₀| < L_x * (ε / L_x) := by nlinarith [abs_nonneg (r₁ - r₀)]
      have hr_eq : L_x * (ε / L_x) = ε := by field_simp [hLx.ne']
      linarith
    have hb1 : ‖basisVec3 i‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hic : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hic with rfl | rfl | rfl <;> simp [basisVec3]
    have hint_c : Continuous (fun r : ℝ => W_lim (i :: α, c, μ, ν) (z 0) (x + r • basisVec3 i)) := by
      refine hline_cont _ (3 * B_sup_ord ((i :: α).length + 1) + 1)
        (by linarith [hBsup_pos ((i :: α).length + 1)]) fun r₀ r₁ => ?_
      have hl := hW_lip (i :: α, c, μ, ν) (z 0) hs_in (z 0) hs_in
        (x + r₀ • basisVec3 i) (x + r₁ • basisVec3 i)
      rw [sub_self, abs_zero, mul_zero, zero_add] at hl
      have hsub : (x + r₁ • basisVec3 i) - (x + r₀ • basisVec3 i) = (r₁ - r₀) • basisVec3 i := by
        rw [sub_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, hb1, mul_one] at hl
      linarith
    have hftc_lim : ∀ τ : ℝ,
        W_lim (α, c, μ, ν) (z 0) (x + τ • basisVec3 i) - W_lim (α, c, μ, ν) (z 0) x =
          ∫ r in (0 : ℝ)..τ, W_lim (i :: α, c, μ, ν) (z 0) (x + r • basisVec3 i) := by
      intro τ
      apply eq_of_abs_sub_nonpos
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨N₁, hN₁⟩ := hW_unif (α, c, μ, ν) (show 0 < ε / 4 by positivity)
      obtain ⟨N₂, hN₂⟩ := hW_unif (i :: α, c, μ, ν) (show 0 < ε / (4 * (|τ| + 1)) by positivity)
      let C_def : ℝ := 4 * B_sup_ord (α.length + 1) + 2 * |τ| * B_sup_ord (α.length + 2) + 1
      have hh_tend_sub : Tendsto (fun n : ℕ => h_sub n * C_def) atTop (𝓝 0) := by
        simpa [h_sub] using hh_tend.mul_const C_def
      obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
        (hh_tend_sub.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))
      let n := max N₁ (max N₂ N₃)
      have hn1 : n ≥ N₁ := le_max_left _ _
      have hn2 : n ≥ N₂ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hn3 : n ≥ N₃ := le_trans (le_max_right _ _) (le_max_right _ _)
      have hfn_c : Continuous (fun r : ℝ =>
          interpS (i :: α, c, μ, ν) n (z 0) (x + r • basisVec3 i)) := by
        refine hline_cont _ (3 * B_sup_ord ((i :: α).length + 1) + 1)
          (by linarith [hBsup_pos ((i :: α).length + 1)]) fun r₀ r₁ => ?_
        have hl := hsub_lip (i :: α, c, μ, ν) n (z 0) hs_in (z 0) hs_in
          (x + r₀ • basisVec3 i) (x + r₁ • basisVec3 i)
        rw [sub_self, abs_zero, mul_zero, zero_add] at hl
        have hsub : (x + r₁ • basisVec3 i) - (x + r₀ • basisVec3 i) = (r₁ - r₀) • basisVec3 i := by
          rw [sub_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, hb1, mul_one] at hl; linarith
      have hint_diff :
          |(∫ r in (0 : ℝ)..τ, interpS (i :: α, c, μ, ν) n (z 0) (x + r • basisVec3 i)) -
            (∫ r in (0 : ℝ)..τ, W_lim (i :: α, c, μ, ν) (z 0) (x + r • basisVec3 i))| ≤ ε / 4 := by
        rw [← intervalIntegral.integral_sub (μ := volume)
          (hfn_c.intervalIntegrable 0 τ) (hint_c.intervalIntegrable 0 τ)]
        have hbd_i := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun r => interpS (i :: α, c, μ, ν) n (z 0) (x + r • basisVec3 i) -
            W_lim (i :: α, c, μ, ν) (z 0) (x + r • basisVec3 i))
          (a := 0) (b := τ) (C := ε / (4 * (|τ| + 1)))
          fun r _ => by rw [Real.norm_eq_abs]; exact (hN₂ n hn2 (z 0) hs_in (x + r • basisVec3 i)).le
        rw [Real.norm_eq_abs, sub_zero] at hbd_i
        have hmul_le : (ε / (4 * (|τ| + 1))) * |τ| ≤ ε / 4 := by
          have hden : 0 < 4 * (|τ| + 1) := by positivity
          have hm := mul_le_mul_of_nonneg_left (show |τ| ≤ |τ| + 1 by linarith)
            (by positivity : 0 ≤ ε / (4 * (|τ| + 1)))
          have hr : (ε / (4 * (|τ| + 1))) * (|τ| + 1) = ε / 4 := by field_simp [hden.ne']
          rwa [hr] at hm
        exact le_trans hbd_i hmul_le
      have hsup_step : ∀ (β : List (Fin 3)) (k_ord : ℕ), β.length ≤ k_ord →
          gridSupNorm (gridIterFwdDiff (h_sub n) β (fun m => w_sub n (z 0) m c μ ν)) ≤
            B_sup_ord k_ord := fun β k_ord hlen =>
        le_trans (gridIterFwdDiff_le_stateSupSum (h_sub n) hlen (w_sub n (z 0)) c μ ν)
          (hw_sup_sub k_ord n (z 0) hs_in)
      have hline_err : |(interpS (α, c, μ, ν) n (z 0) (x + τ • basisVec3 i) -
          interpS (α, c, μ, ν) n (z 0) x) -
          ∫ r in (0 : ℝ)..τ, interpS (i :: α, c, μ, ν) n (z 0) (x + r • basisVec3 i)| < ε / 4 := by
        have hline_n := trilinearInterp3_line_integral_approx hP_pos (N_sub n)
          (gridIterFwdDiff (h_sub n) α (fun m => w_sub n (z 0) m c μ ν)) i x τ
        have h1 : h_sub n * (4 * gridSupNorm (gridFwdDiff (h_sub n) i
              (gridIterFwdDiff (h_sub n) α (fun m => w_sub n (z 0) m c μ ν))) +
            2 * |τ| * gridSupNorm (gridFwdDiff (h_sub n) i (gridFwdDiff (h_sub n) i
              (gridIterFwdDiff (h_sub n) α (fun m => w_sub n (z 0) m c μ ν))))) ≤
            h_sub n * C_def := by
          refine mul_le_mul_of_nonneg_left ?_ (hh_sub_pos n).le
          dsimp only [C_def]
          have hs1 := hsup_step (i :: α) (α.length + 1) (by simp)
          have hs2 := hsup_step (i :: i :: α) (α.length + 2) (by simp)
          have hm2 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg τ))
          dsimp only [gridIterFwdDiff] at hs1 hs2 hm2; linarith
        exact lt_of_le_of_lt (le_trans hline_n h1) (hN₃ n hn3)
      have he_a := hN₁ n hn1 (z 0) hs_in (x + τ • basisVec3 i)
      have he_b := hN₁ n hn1 (z 0) hs_in x
      rw [abs_sub_comm] at he_a he_b
      have hdecomp :
          (W_lim (α, c, μ, ν) (z 0) (x + τ • basisVec3 i) - W_lim (α, c, μ, ν) (z 0) x) -
            (∫ r in (0 : ℝ)..τ, W_lim (i :: α, c, μ, ν) (z 0) (x + r • basisVec3 i)) =
          (W_lim (α, c, μ, ν) (z 0) (x + τ • basisVec3 i) -
            interpS (α, c, μ, ν) n (z 0) (x + τ • basisVec3 i)) -
          (W_lim (α, c, μ, ν) (z 0) x - interpS (α, c, μ, ν) n (z 0) x) +
          ((interpS (α, c, μ, ν) n (z 0) (x + τ • basisVec3 i) -
            interpS (α, c, μ, ν) n (z 0) x) -
            (∫ r in (0 : ℝ)..τ, interpS (i :: α, c, μ, ν) n (z 0) (x + r • basisVec3 i))) +
          ((∫ r in (0 : ℝ)..τ, interpS (i :: α, c, μ, ν) n (z 0) (x + r • basisVec3 i)) -
            (∫ r in (0 : ℝ)..τ, W_lim (i :: α, c, μ, ν) (z 0) (x + r • basisVec3 i))) := by ring
      rw [hdecomp]
      have ht1 := abs_add_le
        ((W_lim (α, c, μ, ν) (z 0) (x + τ • basisVec3 i) -
          interpS (α, c, μ, ν) n (z 0) (x + τ • basisVec3 i)) -
         (W_lim (α, c, μ, ν) (z 0) x - interpS (α, c, μ, ν) n (z 0) x) +
         ((interpS (α, c, μ, ν) n (z 0) (x + τ • basisVec3 i) -
           interpS (α, c, μ, ν) n (z 0) x) -
           (∫ r in (0 : ℝ)..τ, interpS (i :: α, c, μ, ν) n (z 0) (x + r • basisVec3 i))))
        ((∫ r in (0 : ℝ)..τ, interpS (i :: α, c, μ, ν) n (z 0) (x + r • basisVec3 i)) -
          (∫ r in (0 : ℝ)..τ, W_lim (i :: α, c, μ, ν) (z 0) (x + r • basisVec3 i)))
      have ht2 := abs_add_le
        ((W_lim (α, c, μ, ν) (z 0) (x + τ • basisVec3 i) -
          interpS (α, c, μ, ν) n (z 0) (x + τ • basisVec3 i)) -
         (W_lim (α, c, μ, ν) (z 0) x - interpS (α, c, μ, ν) n (z 0) x))
        ((interpS (α, c, μ, ν) n (z 0) (x + τ • basisVec3 i) -
          interpS (α, c, μ, ν) n (z 0) x) -
          (∫ r in (0 : ℝ)..τ, interpS (i :: α, c, μ, ν) n (z 0) (x + r • basisVec3 i)))
      have ht3 := abs_add_le
        (W_lim (α, c, μ, ν) (z 0) (x + τ • basisVec3 i) -
          interpS (α, c, μ, ν) n (z 0) (x + τ • basisVec3 i))
        (-(W_lim (α, c, μ, ν) (z 0) x - interpS (α, c, μ, ν) n (z 0) x))
      rw [← sub_eq_add_neg, abs_neg] at ht3
      linarith
    have hd_int := intervalIntegral.integral_hasDerivAt_right
      (hint_c.intervalIntegrable 0 0)
      (hint_c.stronglyMeasurableAtFilter volume (𝓝 0))
      hint_c.continuousAt
    simp only [zero_smul, add_zero] at hd_int
    have hfn_eq : (fun r : ℝ => W_lim (α, c, μ, ν) ((z + r • basisE4 (spatialIdx4 i)) 0)
        (spatialPart4 (z + r • basisE4 (spatialIdx4 i)))) =
        fun r : ℝ => W_lim (α, c, μ, ν) (z 0) x +
          ∫ u in (0 : ℝ)..r, W_lim (i :: α, c, μ, ν) (z 0) (x + u • basisVec3 i) := by
      funext r; rw [(hz_shift r).1, (hz_shift r).2, ← hftc_lim r]; ring
    rw [hfn_eq]
    simpa using hd_int.const_add (W_lim (α, c, μ, ν) (z 0) x)
  refine ⟨hW_sp_deriv, ?_⟩
  intro K; induction K with
  | zero => intro α c μ ν; exact hW_contOn (α, c, μ, ν)
  | succ K ih =>
      intro α c μ ν
      exact ⟨hW_contOn (α, c, μ, ν), fun i =>
        ⟨fun z => W_lim (i :: α, c, μ, ν) (z 0) (spatialPart4 z),
         hW_sp_deriv α c μ ν i, ih (i :: α) c μ ν⟩⟩

/-- **Parameterized Stage IIIb Existence Theorem (`exists_periodic_reduced_wave_at_slice`)**:
For every `D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A`, there exists a uniform positive
lifespan half-width `δ_life ≤ D.r_u / 4` such that for **every** initial slice height `s₀ < 0`
satisfying `- min (D.r_u / 4) (δ_life / 2) ≤ s₀`, there exists a smooth (`C^∞`) `(2 * D.P_box)`-periodic
Lorentzian reduced Einstein wave solution `S : PeriodicReducedWaveData4 dev R Λ Φ W A D` with
`S.δ_life = δ_life` and `S.s₀ = s₀` (so Stage IIIc can choose `s₀ < 0` arbitrarily close to `0`!). -/
theorem exists_periodic_reduced_wave_at_slice {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) :
    ∃ δ_life : ℝ, 0 < δ_life ∧ δ_life ≤ D.r_u / 4 ∧
      ∀ s₀ : ℝ, s₀ < 0 → - min (D.r_u / 4) (δ_life / 2) ≤ s₀ →
        ∃ S : PeriodicReducedWaveData4 dev R Λ Φ W A D,
          S.δ_life = δ_life ∧ S.s₀ = s₀ := by
  have hP_pos : 0 < D.P_box := by rw [D.hP_eq]; linarith [D.hrx_pos]
  let P : SpacetimePt4 → Fin 4 → ℝ := prescribedGaugeVec4 D.g_bar
  obtain ⟨hP_cd, hP_per, _⟩ :=
    prescribedGaugeVec4_smooth_and_periodic D.hg_bar_cd D.hg_bar_lorentz D.hg_bar_per
  obtain ⟨δ_life, M_energy, hδ_pos, hδ_le_ru, _, hfam⟩ :=
    exists_uniform_grid_wave_family D
  refine ⟨δ_life, hδ_pos, hδ_le_ru, fun s₀ hs₀_neg hs₀_lo => ?_⟩
  have hs₀_ge_half : - (δ_life / 2) ≤ s₀ :=
    le_trans (neg_le_neg (min_le_right (D.r_u / 4) (δ_life / 2))) hs₀_lo
  have hs₀_ge_ru : - (D.r_u / 4) ≤ s₀ :=
    le_trans (neg_le_neg (min_le_left (D.r_u / 4) (δ_life / 2))) hs₀_lo
  have hs₀_I : s₀ ∈ Icc (-D.r_u / 2) 0 :=
    ⟨by linarith [D.hru_pos], le_of_lt hs₀_neg⟩
  let I_cl : Set ℝ := Icc (s₀ - δ_life) (s₀ + δ_life)
  have hI_nonempty : s₀ ∈ I_cl := ⟨by linarith, by linarith⟩
  have h0_in_Ioo : (0 : ℝ) ∈ Ioo (s₀ - δ_life) (s₀ + δ_life) := ⟨by linarith, by linarith⟩
  have hs₀_in_Ioo : s₀ ∈ Ioo (s₀ - δ_life) (s₀ + δ_life) := ⟨by linarith, by linarith⟩
  let N_dyad : ℕ → ℕ := fun n => 2 ^ (n + 1)
  have hN_nz : ∀ n : ℕ, NeZero (N_dyad n) :=
    fun n => ⟨pow_ne_zero (n + 1) (by norm_num)⟩
  let h_dyad : ℕ → ℝ := fun n => 2 * D.P_box / (N_dyad n : ℝ)
  have hh_dyad_pos : ∀ n : ℕ, 0 < h_dyad n :=
    fun n => div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos (N_dyad n)))
  have hh_dyad_tend : Tendsto h_dyad atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => ((N_dyad n : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have h2 : (fun n : ℕ => ((N_dyad n : ℕ) : ℝ)) = fun n => 2 * (2 : ℝ) ^ n := by
        funext n; dsimp only [N_dyad]; push_cast; ring
      rw [h2]; exact Filter.Tendsto.const_mul_atTop (by norm_num) h1
    simpa [h_dyad, div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 * D.P_box)).mul (tendsto_inv_atTop_zero.comp hpow)
  choose w_dyad hw_init hw_sym hw_cd hw_near hw_ode hw_energy using
    fun n : ℕ => hfam s₀ hs₀_I (N_dyad n)
  let B_sup_ord : ℕ → ℝ := fun r =>
    stateSupFromEnergyConst D.P_box r (r + 3) * Real.sqrt (1 + M_energy (r + 3)) + 1
  have hBsup_pos : ∀ r : ℕ, 0 < B_sup_ord r := fun r =>
    add_pos_of_nonneg_of_pos
      (mul_nonneg (stateSupFromEnergyConst_pos hP_pos r (r + 3)).le (Real.sqrt_nonneg _))
      zero_lt_one
  have hw_sup_ord : ∀ (r : ℕ) (n : ℕ), ∀ s ∈ I_cl,
      gridWaveStateSupSum (h_dyad n) r (w_dyad n s) ≤ B_sup_ord r := by
    intro r n s hs
    have hn5 : ∀ m : Grid3 (N_dyad n), matL1Norm4 (symPart4 (w_dyad n s m 0) - etaMat4) ≤ 1 / 5 := by
      intro m; rw [symPart4_eq_self (hw_sym n s m 0)]
      exact le_trans (hw_near n s hs m) (by norm_num)
    have h1 := gridWaveStateSupSum_le_of_energy hP_pos (r := r) (k := r + 3) le_rfl hn5
    have h2 := hw_energy n (r + 3) s hs
    have hm := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith :
        1 + gridWaveEnergy (h_dyad n) (r + 3) (w_dyad n s) ≤ 1 + M_energy (r + 3)))
      (stateSupFromEnergyConst_pos hP_pos r (r + 3)).le
    dsimp only [B_sup_ord, h_dyad] at h1 hm ⊢; linarith
  let T_cl : ℝ := max (|s₀ - δ_life|) (|s₀ + δ_life|) + 1
  have hI_sub_T : I_cl ⊆ Icc (-T_cl) T_cl := fun s hs =>
    ⟨by dsimp only [T_cl]; linarith [hs.1, neg_le_abs (s₀ - δ_life), le_max_left |s₀ - δ_life| |s₀ + δ_life|],
     by dsimp only [T_cl]; linarith [hs.2, le_abs_self (s₀ + δ_life), le_max_right |s₀ - δ_life| |s₀ + δ_life|]⟩
  have hrhs_sup_ord : ∀ r : ℕ, ∃ C_rhs_r : ℝ, 0 ≤ C_rhs_r ∧
      ∀ (n : ℕ), ∀ s ∈ I_cl, ∀ α ∈ multiIndicesUpTo3 r, ∀ (c : Fin 5) (μ ν : Fin 4),
        gridSupNorm (gridIterFwdDiff (h_dyad n) α
          (fun m => gridWaveRHS D.P_box (N_dyad n) P s (w_dyad n s) m c μ ν)) ≤ C_rhs_r := by
    intro r
    let k_r : ℕ := 2 * r + 2
    obtain ⟨C_cf, hCcf_nn, hcf⟩ :=
      exists_tame_redWave_coeffs hP_pos hP_cd hP_per T_cl k_r (B_sup_ord (r + 2))
    let Mr_card : ℝ := ((multiIndicesUpTo3 r).card : ℝ)
    let C_rhs_r : ℝ := 15 * (Mr_card * (2 : ℝ) ^ r * C_cf * B_sup_ord (r + 2)) + C_cf
    refine ⟨C_rhs_r, by have := hBsup_pos (r + 2); dsimp only [C_rhs_r, Mr_card]; positivity,
      fun n s hs α hα c μ ν => ?_⟩
    have hr_le_half : r ≤ (k_r + 1) / 2 := by dsimp only [k_r]; omega
    have hmax_le : max 1 ((k_r + 1) / 2) ≤ r + 2 := by dsimp only [k_r]; omega
    have hsup_kr : gridWaveStateSupSum (h_dyad n) (max 1 ((k_r + 1) / 2)) (w_dyad n s) ≤ B_sup_ord (r + 2) :=
      le_trans (Finset.sum_le_sum fun c' _ => Finset.sum_le_sum fun α' _ =>
        Finset.sum_le_sum fun β' _ => gridDiffSupNorm_mono (h_dyad n) hmax_le _)
        (hw_sup_ord (r + 2) n s hs)
    obtain ⟨_, hB_t, hFt_t⟩ := hcf (N_dyad n) s (hI_sub_T hs) (w_dyad n s) (hw_sym n s)
      (fun m => le_trans (hw_near n s hs m) (by norm_num)) hsup_kr
    let B_op : Fin 3 → Fin 5 → Grid3 (N_dyad n) → ℝ :=
      fun j d m => ((redWaveA0 (w_dyad n s m 0))⁻¹ * redWaveAk (w_dyad n s m 0) j) c d
    let F_op : Grid3 (N_dyad n) → ℝ := fun m =>
      ((redWaveA0 (w_dyad n s m 0))⁻¹.mulVec
        (fun d => redWaveNodeSource5 P (mkSpacetimePt4 s (gridPoint3 D.P_box (N_dyad n) m))
          (w_dyad n s m) d μ ν)) c
    have hB_dr : ∀ j d, gridDiffSupNorm (h_dyad n) r (B_op j d) ≤ C_cf :=
      fun j d => le_trans (gridDiffSupNorm_mono _ hr_le_half _) (hB_t j c d).sup_le
    have hF_dr : gridSupNorm (gridIterFwdDiff (h_dyad n) α F_op) ≤ C_cf :=
      le_trans (Finset.single_le_sum (f := fun β => gridSupNorm (gridIterFwdDiff (h_dyad n) β F_op))
        (fun _ _ => gridSupNorm_nonneg _) hα)
        (le_trans (gridDiffSupNorm_mono _ hr_le_half _) (hFt_t c μ ν).sup_le)
    have hcen_dr : ∀ j d,
        gridDiffSupNorm (h_dyad n) r (gridCenDiff (h_dyad n) j (fun m => w_dyad n s m d μ ν)) ≤
          B_sup_ord (r + 2) := by
      intro j d
      have hw_r1 : gridDiffSupNorm (h_dyad n) (r + 1) (fun m => w_dyad n s m d μ ν) ≤ B_sup_ord (r + 2) :=
        le_trans (gridDiffSupNorm_mono _ (by omega : r + 1 ≤ r + 2) _)
          (le_trans
            (le_trans (Finset.single_le_sum (f := fun ν' => gridDiffSupNorm (h_dyad n) (r + 2) (fun m => w_dyad n s m d μ ν'))
              (fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ ν))
              (le_trans (Finset.single_le_sum (f := fun μ' => ∑ ν', gridDiffSupNorm (h_dyad n) (r + 2) (fun m => w_dyad n s m d μ' ν'))
                (fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _) (Finset.mem_univ μ))
                (Finset.single_le_sum (f := fun c' => ∑ μ', ∑ ν', gridDiffSupNorm (h_dyad n) (r + 2) (fun m => w_dyad n s m c' μ' ν'))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gridDiffSupNorm_nonneg _ _ _)
                  (Finset.mem_univ d))))
            (hw_sup_ord (r + 2) n s hs))
      exact le_trans (gridDiffSupNorm_cenDiff_le (hh_dyad_pos n).le r j _) hw_r1
    refine gridSupNorm_le_iff.mpr fun m => ?_
    have hrhs_fn : (fun n' => gridWaveRHS D.P_box (N_dyad n) P s (w_dyad n s) n' c μ ν) =
        fun n' => - (∑ j : Fin 3, ∑ d : Fin 5,
          B_op j d n' * gridCenDiff (h_dyad n) j (fun q => w_dyad n s q d μ ν) n') + F_op n' :=
      funext fun _ => rfl
    have hd_split : gridIterFwdDiff (h_dyad n) α
        (fun n' => gridWaveRHS D.P_box (N_dyad n) P s (w_dyad n s) n' c μ ν) m =
        - (∑ j : Fin 3, ∑ d : Fin 5, gridIterFwdDiff (h_dyad n) α
            (fun n' => B_op j d n' * gridCenDiff (h_dyad n) j (fun q => w_dyad n s q d μ ν) n') m) +
        gridIterFwdDiff (h_dyad n) α F_op m := by
      rw [hrhs_fn, congrFun (gridIterFwdDiff_add (h_dyad n) α _ _) m,
        congrFun (gridIterFwdDiff_neg (h_dyad n) α _) m,
        congrFun (gridIterFwdDiff_finset_sum Finset.univ (h_dyad n) α _) m]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun j _ =>
        congrFun (gridIterFwdDiff_finset_sum Finset.univ (h_dyad n) α _) m
    rw [hd_split]
    have hprod_bd : ∀ j d,
        |gridIterFwdDiff (h_dyad n) α
          (fun n' => B_op j d n' * gridCenDiff (h_dyad n) j (fun q => w_dyad n s q d μ ν) n') m| ≤
        Mr_card * (2 : ℝ) ^ r * C_cf * B_sup_ord (r + 2) := by
      intro j d
      have hp := gridDiffSupNorm_mul_le (hh_dyad_pos n).ne' r (B_op j d)
        (gridCenDiff (h_dyad n) j (fun q => w_dyad n s q d μ ν))
      have h1 := le_trans (abs_le_gridSupNorm _ m)
        (Finset.single_le_sum (f := fun β => gridSupNorm (gridIterFwdDiff (h_dyad n) β
            (fun n' => B_op j d n' * gridCenDiff (h_dyad n) j (fun q => w_dyad n s q d μ ν) n')))
          (fun _ _ => gridSupNorm_nonneg _) hα)
      have hm := mul_le_mul (hB_dr j d) (hcen_dr j d) (gridDiffSupNorm_nonneg _ _ _) hCcf_nn
      have hm2 := mul_le_mul_of_nonneg_left hm
        (by dsimp only [Mr_card]; positivity : (0 : ℝ) ≤ Mr_card * (2 : ℝ) ^ r)
      have hr : (Mr_card * (2 : ℝ) ^ r) * (C_cf * B_sup_ord (r + 2)) =
          Mr_card * (2 : ℝ) ^ r * C_cf * B_sup_ord (r + 2) := by ring
      rw [hr] at hm2
      have hpa : ((multiIndicesUpTo3 r).card : ℝ) * (2 : ℝ) ^ r *
          gridDiffSupNorm (h_dyad n) r (B_op j d) *
          gridDiffSupNorm (h_dyad n) r (gridCenDiff (h_dyad n) j (fun q => w_dyad n s q d μ ν)) =
          (Mr_card * (2 : ℝ) ^ r) * (gridDiffSupNorm (h_dyad n) r (B_op j d) *
            gridDiffSupNorm (h_dyad n) r (gridCenDiff (h_dyad n) j (fun q => w_dyad n s q d μ ν))) := by
        dsimp only [Mr_card]; ring
      rw [hpa] at hp
      exact le_trans h1 (le_trans hp hm2)
    have htri1 := abs_add_le
      (- ∑ j : Fin 3, ∑ d : Fin 5, gridIterFwdDiff (h_dyad n) α
        (fun n' => B_op j d n' * gridCenDiff (h_dyad n) j (fun q => w_dyad n s q d μ ν) n') m)
      (gridIterFwdDiff (h_dyad n) α F_op m)
    rw [abs_neg] at htri1
    have hsum_bd : |∑ j : Fin 3, ∑ d : Fin 5, gridIterFwdDiff (h_dyad n) α
        (fun n' => B_op j d n' * gridCenDiff (h_dyad n) j (fun q => w_dyad n s q d μ ν) n') m| ≤
        15 * (Mr_card * (2 : ℝ) ^ r * C_cf * B_sup_ord (r + 2)) := by
      calc |∑ j : Fin 3, ∑ d : Fin 5, _|
          ≤ ∑ j : Fin 3, ∑ d : Fin 5, |gridIterFwdDiff (h_dyad n) α _ m| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _j : Fin 3, ∑ _d : Fin 5, (Mr_card * (2 : ℝ) ^ r * C_cf * B_sup_ord (r + 2)) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun d _ => hprod_bd j d
        _ = 15 * (Mr_card * (2 : ℝ) ^ r * C_cf * B_sup_ord (r + 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hf_m := le_trans (abs_le_gridSupNorm _ m) hF_dr
    dsimp only [C_rhs_r]; linarith [htri1, hsum_bd, hf_m]
  choose C_rhs_ord hCrhs_ord_nn hCrhs_ord_bd using hrhs_sup_ord
  -- Diagonal Arzelà–Ascoli extraction on compact `Q_cpt`:
  let Q_cpt := ↥I_cl × ↥(Metric.closedBall (0 : Vec3) (3 * D.P_box))
  have : Nonempty I_cl := ⟨⟨s₀, hI_nonempty⟩⟩
  let IdxT := List (Fin 3) × Fin 5 × Fin 4 × Fin 4
  have : Nonempty IdxT := ⟨([], 0, 0, 0)⟩
  let interpIdx : IdxT → ℕ → ℝ → Vec3 → ℝ := fun idx n s x =>
    trilinearInterp3 D.P_box (N_dyad n)
      (gridIterFwdDiff (h_dyad n) idx.1 (fun m => w_dyad n s m idx.2.1 idx.2.2.1 idx.2.2.2)) x
  have hinterp_bd : ∀ (idx : IdxT) (n : ℕ), ∀ s ∈ I_cl, ∀ x : Vec3,
      |interpIdx idx n s x| ≤ B_sup_ord idx.1.length := by
    intro idx n s hs x
    exact le_trans (trilinearInterp3_abs_le D.P_box (N_dyad n) _ x)
      (le_trans
        (gridIterFwdDiff_le_stateSupSum (h_dyad n) le_rfl (w_dyad n s) idx.2.1 idx.2.2.1 idx.2.2.2)
        (hw_sup_ord idx.1.length n s hs))
  have hinterp_lip : ∀ (idx : IdxT) (n : ℕ), ∀ s₁ ∈ I_cl, ∀ s₂ ∈ I_cl, ∀ x₁ x₂ : Vec3,
      |interpIdx idx n s₂ x₂ - interpIdx idx n s₁ x₁| ≤
        C_rhs_ord idx.1.length * |s₂ - s₁| +
        (3 * B_sup_ord (idx.1.length + 1)) * ‖x₂ - x₁‖ := by
    intro idx n s₁ hs₁ s₂ hs₂ x₁ x₂
    have hsp_inc : |interpIdx idx n s₂ x₂ - interpIdx idx n s₂ x₁| ≤
        (3 * B_sup_ord (idx.1.length + 1)) * ‖x₂ - x₁‖ := by
      have hl := trilinearInterp3_lipschitz hP_pos (N_dyad n)
        (gridIterFwdDiff (h_dyad n) idx.1 (fun m => w_dyad n s₂ m idx.2.1 idx.2.2.1 idx.2.2.2)) x₁ x₂
      have hsum_le : ∑ i : Fin 3, gridSupNorm (gridFwdDiff (h_dyad n) i
          (gridIterFwdDiff (h_dyad n) idx.1 (fun m => w_dyad n s₂ m idx.2.1 idx.2.2.1 idx.2.2.2))) ≤
          3 * B_sup_ord (idx.1.length + 1) := by
        calc ∑ i : Fin 3, _ ≤ ∑ _i : Fin 3, B_sup_ord (idx.1.length + 1) :=
              Finset.sum_le_sum fun i _ =>
                le_trans
                  (gridIterFwdDiff_le_stateSupSum (h_dyad n)
                    (α := i :: idx.1) (k := idx.1.length + 1) (by simp)
                    (w_dyad n s₂) idx.2.1 idx.2.2.1 idx.2.2.2)
                  (hw_sup_ord (idx.1.length + 1) n s₂ hs₂)
          _ = 3 * B_sup_ord (idx.1.length + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
      exact le_trans hl (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _))
    have htm_inc : |interpIdx idx n s₂ x₁ - interpIdx idx n s₁ x₁| ≤
        C_rhs_ord idx.1.length * |s₂ - s₁| := by
      let g_t : ℝ → ℝ := fun τ => interpIdx idx n τ x₁
      let g'_t : ℝ → ℝ := fun τ =>
        trilinearInterp3 D.P_box (N_dyad n)
          (gridIterFwdDiff (h_dyad n) idx.1
            (fun m => gridWaveRHS D.P_box (N_dyad n) P τ (w_dyad n τ) m idx.2.1 idx.2.2.1 idx.2.2.2)) x₁
      have hgd : ∀ τ ∈ I_cl, HasDerivAt g_t (g'_t τ) τ ∧ |g'_t τ| ≤ C_rhs_ord idx.1.length := by
        intro τ hτ
        exact ⟨hasDerivAt_trilinearInterp3_time D.P_box (N_dyad n)
            (hasDerivAt_gridIterFwdDiff (h_dyad n) idx.1
              (fun m => hw_ode n τ hτ m idx.2.1 idx.2.2.1 idx.2.2.2)) x₁,
          le_trans (trilinearInterp3_abs_le D.P_box (N_dyad n) _ x₁)
            (hCrhs_ord_bd idx.1.length n τ hτ idx.1
              (mem_multiIndicesUpTo3_iff.mpr le_rfl) idx.2.1 idx.2.2.1 idx.2.2.2)⟩
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g_t) (f' := g'_t) (C := C_rhs_ord idx.1.length) (s := I_cl)
        (fun τ hτ => (hgd τ hτ).1.hasDerivWithinAt)
        (fun τ hτ => by rw [Real.norm_eq_abs]; exact (hgd τ hτ).2)
        (convex_Icc _ _) hs₁ hs₂
    have ht := abs_add_le (interpIdx idx n s₂ x₂ - interpIdx idx n s₂ x₁)
      (interpIdx idx n s₂ x₁ - interpIdx idx n s₁ x₁)
    rw [sub_add_sub_cancel] at ht; linarith
  let L_idx : IdxT → ℝ := fun idx =>
    C_rhs_ord idx.1.length + 3 * B_sup_ord (idx.1.length + 1)
  have hL_idx_nn : ∀ idx : IdxT, 0 ≤ L_idx idx := fun idx =>
    add_nonneg (hCrhs_ord_nn _) (by linarith [hBsup_pos (idx.1.length + 1)])
  have hF_cont : ∀ (idx : IdxT) (n : ℕ),
      Continuous (fun p : Q_cpt => interpIdx idx n p.1.1 p.2.1) := by
    intro idx n
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε / (L_idx idx + 1), div_pos hε (by linarith [hL_idx_nn idx]), fun q hq => ?_⟩
    rw [Real.dist_eq]
    have hl := hinterp_lip idx n p.1.1 p.1.2 q.1.1 q.1.2 p.2.1 q.2.1
    have hd1 : |q.1.1 - p.1.1| ≤ dist q p := by
      rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hd2 : ‖q.2.1 - p.2.1‖ ≤ dist q p := by
      rw [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm]; exact le_max_right _ _
    have htot : |interpIdx idx n q.1.1 q.2.1 - interpIdx idx n p.1.1 p.2.1| ≤
        L_idx idx * dist q p := by
      dsimp only [L_idx]
      have hm1 := mul_le_mul_of_nonneg_left hd1 (hCrhs_ord_nn idx.1.length)
      have hm2 := mul_le_mul_of_nonneg_left hd2
        (show (0 : ℝ) ≤ 3 * B_sup_ord (idx.1.length + 1) by linarith [hBsup_pos (idx.1.length + 1)])
      linarith
    have hlt : L_idx idx * dist q p < (L_idx idx + 1) * (ε / (L_idx idx + 1)) := by
      nlinarith [hL_idx_nn idx, dist_nonneg (x := q) (y := p)]
    have hr : (L_idx idx + 1) * (ε / (L_idx idx + 1)) = ε := by
      have hLp : (0 : ℝ) < L_idx idx + 1 := by linarith [hL_idx_nn idx]
      field_simp [hLp.ne']
    linarith
  let F_bcf : IdxT → ℕ → Q_cpt →ᵇ ℝ := fun idx n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun p => interpIdx idx n p.1.1 p.2.1, hF_cont idx n⟩
  obtain ⟨φ, g_bcf, hφ_mono, hφ_tend⟩ := exists_diagonal_subseq_bcf (α := Q_cpt) (ι := IdxT) F_bcf
    (fun idx => B_sup_ord idx.1.length) L_idx hL_idx_nn
    (fun idx n p => by
      simp only [F_bcf, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      exact hinterp_bd idx n p.1.1 p.1.2 p.2.1)
    (fun idx n p q => by
      have hl := hinterp_lip idx n q.1.1 q.1.2 p.1.1 p.1.2 q.2.1 p.2.1
      have hd1 : |p.1.1 - q.1.1| ≤ dist p q := by
        rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hd2 : ‖p.2.1 - q.2.1‖ ≤ dist p q := by
        rw [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm]; exact le_max_right _ _
      simp only [F_bcf, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, L_idx]
      have hm1 := mul_le_mul_of_nonneg_left hd1 (hCrhs_ord_nn idx.1.length)
      have hm2 := mul_le_mul_of_nonneg_left hd2
        (show (0 : ℝ) ≤ 3 * B_sup_ord (idx.1.length + 1) by linarith [hBsup_pos (idx.1.length + 1)])
      linarith)
  let clampI : ℝ → I_cl := fun s =>
    ⟨max (s₀ - δ_life) (min (s₀ + δ_life) s),
     ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hclamp_id : ∀ s ∈ I_cl, (clampI s).1 = s := fun s hs => by
    dsimp only [clampI]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let W_lim : IdxT → ℝ → Vec3 → ℝ := fun idx s x =>
    g_bcf idx (clampI s, ⟨periodicRep3 D.P_box x, periodicRep3_mem_closedBall hP_pos x⟩)
  have hW_unif : ∀ (idx : IdxT) {ε : ℝ}, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ∈ I_cl, ∀ x : Vec3,
        |interpIdx idx (φ n) s x - W_lim idx s x| < ε := by
    intro idx ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hφ_tend idx) ε hε
    refine ⟨N₀, fun n hn s hs x => ?_⟩
    have hper_n : interpIdx idx (φ n) s x = interpIdx idx (φ n) s (periodicRep3 D.P_box x) :=
      (periodic_eq_at_periodicRep3 (trilinearInterp3_periodic hP_pos (N_dyad (φ n)) _) x).symm
    rw [hper_n]
    let q_pt : Q_cpt := (⟨s, hs⟩, ⟨periodicRep3 D.P_box x, periodicRep3_mem_closedBall hP_pos x⟩)
    have hcl_eq : (clampI s, ⟨periodicRep3 D.P_box x, periodicRep3_mem_closedBall hP_pos x⟩) = q_pt := by
      ext1; exact Subtype.ext (hclamp_id s hs); rfl
    dsimp only [W_lim]; rw [hcl_eq]
    have hle := BoundedContinuousFunction.dist_coe_le_dist (f := F_bcf idx (φ n)) (g := g_bcf idx) q_pt
    rw [Real.dist_eq] at hle
    exact lt_of_le_of_lt hle (hN₀ n hn)
  have hW_pt : ∀ (idx : IdxT), ∀ s ∈ I_cl, ∀ x : Vec3,
      Tendsto (fun n : ℕ => interpIdx idx (φ n) s x) atTop (𝓝 (W_lim idx s x)) := by
    intro idx s hs x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hW_unif idx hε
    exact ⟨N₀, fun n hn => by rw [Real.dist_eq]; exact hN₀ n hn s hs x⟩
  have hW_lip : ∀ (idx : IdxT), ∀ s₁ ∈ I_cl, ∀ s₂ ∈ I_cl, ∀ x₁ x₂ : Vec3,
      |W_lim idx s₂ x₂ - W_lim idx s₁ x₁| ≤
        C_rhs_ord idx.1.length * |s₂ - s₁| +
        (3 * B_sup_ord (idx.1.length + 1)) * ‖x₂ - x₁‖ := by
    intro idx s₁ hs₁ s₂ hs₂ x₁ x₂
    exact le_of_tendsto (((hW_pt idx s₂ hs₂ x₂).sub (hW_pt idx s₁ hs₁ x₁)).abs)
      (Filter.Eventually.of_forall fun n => hinterp_lip idx (φ n) s₁ hs₁ s₂ hs₂ x₁ x₂)
  -- Periodicity of `W_lim ([], 0, μ, ν)` for ALL `s : ℝ` (holds automatically by `periodicRep3`!):
  have hW_per_all : ∀ (idx : IdxT) (s : ℝ) (x : Vec3) (k : Fin 3),
      W_lim idx s (x + (2 * D.P_box) • basisVec3 k) = W_lim idx s x := by
    intro idx s x k
    have hs_cl : (clampI s).1 ∈ I_cl := (clampI s).2
    have hcl_eq : clampI (clampI s).1 = clampI s := Subtype.ext (hclamp_id _ hs_cl)
    have ht1 := hW_pt idx (clampI s).1 hs_cl (x + (2 * D.P_box) • basisVec3 k)
    have ht2 : Tendsto (fun n : ℕ => interpIdx idx (φ n) (clampI s).1 (x + (2 * D.P_box) • basisVec3 k))
        atTop (𝓝 (W_lim idx (clampI s).1 x)) := by
      have hfn : (fun n : ℕ => interpIdx idx (φ n) (clampI s).1 (x + (2 * D.P_box) • basisVec3 k)) =
          fun n => interpIdx idx (φ n) (clampI s).1 x :=
        funext fun n => trilinearInterp3_periodic hP_pos (N_dyad (φ n)) _ x k
      rw [hfn]; exact hW_pt idx (clampI s).1 hs_cl x
    have heq := tendsto_nhds_unique ht1 ht2
    dsimp only [W_lim] at heq ⊢
    rwa [hcl_eq] at heq
  let U_slab : Set SpacetimePt4 := {z : SpacetimePt4 | z 0 ∈ Ioo (s₀ - δ_life) (s₀ + δ_life)}
  have hU_open : IsOpen U_slab := isOpen_Ioo.preimage (coordCLM4 0).continuous
  have hU_sub_I : ∀ z ∈ U_slab, z 0 ∈ I_cl := fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  obtain ⟨hW_sp_deriv, hW_sp_jet⟩ :=
    spatial_jet_of_subseq_wave_lim (P_box := D.P_box) (s₀ := s₀) (δ := δ_life) hP_pos
      (N_sub := fun n => N_dyad (φ n)) (hh_dyad_tend.comp hφ_mono.tendsto_atTop)
      (w_sub := fun n => w_dyad (φ n)) hBsup_pos hCrhs_ord_nn
      (fun r n s hs => hw_sup_ord r (φ n) s hs)
      (fun idx n s₁ hs₁ s₂ hs₂ x₁ x₂ => hinterp_lip idx (φ n) s₁ hs₁ s₂ hs₂ x₁ x₂)
      (W_lim := W_lim) (fun idx {ε : ℝ} hε => hW_unif idx hε) hW_lip
  let W_cont : SpacetimePt4 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun z c => Matrix.of fun μ ν => W_lim ([], c, μ, ν) (z 0) (spatialPart4 z)
  let dW_cont : Fin 3 → SpacetimePt4 → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun i z c => Matrix.of fun μ ν => W_lim ([i], c, μ, ν) (z 0) (spatialPart4 z)
  have hW_sym : ∀ z ∈ U_slab, ∀ c : Fin 5, (W_cont z c).IsSymm := by
    intro z hz c; ext μ ν
    dsimp only [Matrix.transpose_apply, W_cont, Matrix.of_apply]
    have ht1 := hW_pt ([], c, ν, μ) (z 0) (hU_sub_I z hz) (spatialPart4 z)
    have ht2 : Tendsto (fun n : ℕ => interpIdx ([], c, ν, μ) (φ n) (z 0) (spatialPart4 z))
        atTop (𝓝 (W_lim ([], c, μ, ν) (z 0) (spatialPart4 z))) := by
      have hfn : (fun n : ℕ => interpIdx ([], c, ν, μ) (φ n) (z 0) (spatialPart4 z)) =
          fun n => interpIdx ([], c, μ, ν) (φ n) (z 0) (spatialPart4 z) := by
        funext n; dsimp only [interpIdx, gridIterFwdDiff]
        congr 1; funext m; exact (hw_sym (φ n) (z 0) m c).apply μ ν
      rw [hfn]; exact hW_pt ([], c, μ, ν) (z 0) (hU_sub_I z hz) (spatialPart4 z)
    exact tendsto_nhds_unique ht1 ht2
  have hW_near : ∀ z ∈ U_slab, matL1Norm4 (W_cont z 0 - etaMat4) ≤ 1 / 10 := by
    intro z hz
    have hs := hU_sub_I z hz
    let x := spatialPart4 z
    have ht : Tendsto (fun n : ℕ =>
        ∑ μ : Fin 4, ∑ ν : Fin 4, |interpIdx ([], 0, μ, ν) (φ n) (z 0) x - etaMat4 μ ν|)
        atTop (𝓝 (matL1Norm4 (W_cont z 0 - etaMat4))) := by
      dsimp only [matL1Norm4, W_cont]
      refine tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ => ?_
      simp only [Matrix.sub_apply, Matrix.of_apply]
      exact ((hW_pt ([], 0, μ, ν) (z 0) hs x).sub tendsto_const_nhds).abs
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
    have hlin_pt : ∀ μ ν : Fin 4,
        interpIdx ([], 0, μ, ν) (φ n) (z 0) x - etaMat4 μ ν =
          trilinearInterp3 D.P_box (N_dyad (φ n))
            (fun m => w_dyad (φ n) (z 0) m 0 μ ν - etaMat4 μ ν) x := by
      intro μ ν; dsimp only [interpIdx, gridIterFwdDiff]
      have hc : trilinearInterp3 D.P_box (N_dyad (φ n)) (fun _ => etaMat4 μ ν) x = etaMat4 μ ν := by
        dsimp only [trilinearInterp3]; simp_rw [interp1D_const]
      have hl := trilinearInterp3_linear D.P_box (N_dyad (φ n)) 1 (-1)
        (fun m => w_dyad (φ n) (z 0) m 0 μ ν) (fun _ => etaMat4 μ ν) x
      have hfn : (fun m => 1 * w_dyad (φ n) (z 0) m 0 μ ν + (-1) * etaMat4 μ ν) =
          fun m => w_dyad (φ n) (z 0) m 0 μ ν - etaMat4 μ ν := by funext m; ring
      rw [hfn, hc] at hl; linarith
    simp_rw [hlin_pt]
    have hsum_1d : ∀ {ι : Type} (S : Finset ι) (f : ι → ZMod (N_dyad (φ n)) → ℝ) (t : ℝ),
        ∑ a ∈ S, |interp1D D.P_box (N_dyad (φ n)) (f a) t| ≤
          interp1D D.P_box (N_dyad (φ n)) (fun j => ∑ a ∈ S, |f a j|) t := by
      intro ι S f t; dsimp only [interp1D]
      set u := (t + D.P_box) / (2 * D.P_box / (N_dyad (φ n) : ℝ))
      set q := Int.floor u; set θ := u - (q : ℝ)
      have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le u)
      have h1θ : 0 ≤ 1 - θ := by linarith [(Int.lt_floor_add_one u).le]
      calc ∑ a ∈ S, |(1 - θ) * f a (q : ZMod (N_dyad (φ n))) + θ * f a (((q + 1 : ℤ) : ZMod (N_dyad (φ n))))|
          ≤ ∑ a ∈ S, ((1 - θ) * |f a (q : ZMod (N_dyad (φ n)))| +
              θ * |f a (((q + 1 : ℤ) : ZMod (N_dyad (φ n))))|) := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ0]
        _ = (1 - θ) * (∑ a ∈ S, |f a (q : ZMod (N_dyad (φ n)))|) +
            θ * (∑ a ∈ S, |f a (((q + 1 : ℤ) : ZMod (N_dyad (φ n))))|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1d_mono : ∀ (f g : ZMod (N_dyad (φ n)) → ℝ) (t : ℝ), (∀ j, f j ≤ g j) →
        interp1D D.P_box (N_dyad (φ n)) f t ≤ interp1D D.P_box (N_dyad (φ n)) g t := by
      intro f g t hfg; dsimp only [interp1D]
      set u := (t + D.P_box) / (2 * D.P_box / (N_dyad (φ n) : ℝ))
      set q := Int.floor u; set θ := u - (q : ℝ)
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hfg _) (by linarith [(Int.lt_floor_add_one u).le]))
        (mul_le_mul_of_nonneg_left (hfg _) (sub_nonneg.mpr (Int.floor_le u)))
    rw [← Finset.sum_product' (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 4))]
    dsimp only [trilinearInterp3]
    refine le_trans (hsum_1d ((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))) _ (x 0)) ?_
    refine le_trans (h1d_mono _ (fun _ => (1 / 10 : ℝ)) (x 0) fun j₀ => ?_)
      (le_of_eq (interp1D_const _ _ _ _))
    refine le_trans (hsum_1d ((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))) _ (x 1)) ?_
    refine le_trans (h1d_mono _ (fun _ => (1 / 10 : ℝ)) (x 1) fun j₁ => ?_)
      (le_of_eq (interp1D_const _ _ _ _))
    refine le_trans (hsum_1d ((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))) _ (x 2)) ?_
    refine le_trans (h1d_mono _ (fun _ => (1 / 10 : ℝ)) (x 2) fun j₂ => ?_)
      (le_of_eq (interp1D_const _ _ _ _))
    rw [Finset.sum_product]
    exact hw_near (φ n) (z 0) hs (mkGrid3 j₀ j₁ j₂)
  -- Time ODE limit via `contWave_time_deriv_of_subseq_limit`:
  have hW_time_deriv : ∀ (c : Fin 5) (μ ν : Fin 4), ∀ z ∈ U_slab,
      HasDerivAt (fun r : ℝ => W_cont (z + r • basisE4 0) c μ ν)
        (contWaveRHS P z (W_cont z) (fun i => dW_cont i z) c μ ν) 0 := by
    intro c μ ν z hz
    exact contWave_time_deriv_of_subseq_limit (B_sup := B_sup_ord 3) hP_pos hP_cd hP_per hδ_pos
      (fun n => N_dyad (φ n)) (hh_dyad_tend.comp hφ_mono.tendsto_atTop)
      (fun n => w_dyad (φ n))
      (fun n => hw_sym (φ n))
      (fun n => hw_cd (φ n))
      (fun n => hw_near (φ n))
      (fun n => hw_ode (φ n))
      (hBsup_pos 3)
      (fun n => hw_sup_ord 3 (φ n))
      (fun s y c' => Matrix.of fun α' β' => W_lim ([], c', α', β') s y)
      (fun i s y c' => Matrix.of fun α' β' => W_lim ([i], c', α', β') s y)
      (fun c' α' β' {ε : ℝ} hε => hW_unif ([], c', α', β') hε)
      (fun i c' α' β' {ε : ℝ} hε => hW_unif ([i], c', α', β') hε)
      c μ ν hz
  -- Inductive `TimeSpatialSmooth M U_slab` bootstrap for ALL `M : ℕ`, giving `ContDiffOn ℝ ⊤`!
  have hW_ts_all : ∀ (M : ℕ) (c : Fin 5) (μ ν : Fin 4),
      TimeSpatialSmooth M U_slab (fun z => W_cont z c μ ν) := by
    intro M; induction M with
    | zero => intro c μ ν K; exact hW_sp_jet K [] c μ ν
    | succ M ih =>
        have hdW_ts : ∀ (i : Fin 3) (d : Fin 5) (α β : Fin 4),
            TimeSpatialSmooth M U_slab (fun z => dW_cont i z d α β) :=
          fun i d α β => (ih d α β).spatial_deriv hU_open (hW_sp_deriv [] d α β i)
        intro c μ ν
        exact ⟨fun K => hW_sp_jet K [] c μ ν,
          fun z => contWaveRHS P z (W_cont z) (fun i => dW_cont i z) c μ ν,
          hW_time_deriv c μ ν,
          contWaveRHS_timeSpatialSmooth hU_open hP_cd hW_sym
            (fun z hz => le_trans (hW_near z hz) (by norm_num)) ih hdW_ts c μ ν⟩
  have hW_cd : ∀ (c : Fin 5) (μ ν : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => W_cont z c μ ν) U_slab :=
    fun c μ ν => contDiffOn_infty.mpr fun M => contDiffOn_of_timeSpatialSmooth hU_open (hW_ts_all M c μ ν)
  -- Identify `pderivE4` with `W_time_deriv` and `dW_cont` on `U_slab`:
  have hW_ode_pderiv : ∀ z ∈ U_slab, ∀ (c : Fin 5) (μ ν : Fin 4),
      pderivE4 0 (fun w => W_cont w c μ ν) z =
        contWaveRHS P z (W_cont z)
          (fun i d => Matrix.of fun α β => pderivE4 (spatialIdx4 i) (fun w => W_cont w d α β) z)
          c μ ν := by
    intro z hz c μ ν
    have hd_p0 := hasDerivAt_pderivE4_dir hU_open ((hW_cd c μ ν).of_le (by simp)) hz 0
    have hd_t0 := hW_time_deriv c μ ν z hz
    have hdW_eq : (fun i d => Matrix.of fun α β => pderivE4 (spatialIdx4 i) (fun w => W_cont w d α β) z) =
        fun i => dW_cont i z := by
      funext i d; ext α β
      exact (hasDerivAt_pderivE4_dir hU_open ((hW_cd d α β).of_le (by simp)) hz (spatialIdx4 i)).unique
        (hW_sp_deriv [] d α β i z hz)
    rw [hdW_eq]
    exact hd_p0.unique hd_t0
  -- Initial data matching on `{z 0 = s₀}` via `tendsto_trilinear_periodic_sample`:
  have hd_gbar_per : ∀ (a μ ν : Fin 4) (z : SpacetimePt4) (k : Fin 3),
      pderivE4 a (fun q => D.g_bar q μ ν) (z + (2 * D.P_box) • basisE4 (spatialIdx4 k)) =
        pderivE4 a (fun q => D.g_bar q μ ν) z := by
    intro a μ ν z k
    have htr : HasFDerivAt (fun q : SpacetimePt4 => q + (2 * D.P_box) • basisE4 (spatialIdx4 k))
        (ContinuousLinearMap.id ℝ SpacetimePt4) z := by
      simpa using (hasFDerivAt_id z).add_const ((2 * D.P_box) • basisE4 (spatialIdx4 k))
    have hfn : (fun q => D.g_bar q μ ν) =
        (fun q => D.g_bar q μ ν) ∘ (fun q => q + (2 * D.P_box) • basisE4 (spatialIdx4 k)) :=
      funext fun q => congrFun (congrFun (D.hg_bar_per q k).symm μ) ν
    conv_rhs => rw [hfn]
    dsimp only [pderivE4]
    have hd := (((D.hg_bar_cd μ ν).differentiable (by simp)).differentiableAt.hasFDerivAt.comp z htr).fderiv
    rw [hd]; rfl
  have hw_d1_init : ∀ (c : Fin 5) (μ ν : Fin 4) (n : ℕ) (i : Fin 3),
      gridSupNorm (gridFwdDiff (h_dyad (φ n)) i (fun m => w_dyad (φ n) s₀ m c μ ν)) ≤ B_sup_ord 1 :=
    fun c μ ν n i =>
      le_trans
        (gridIterFwdDiff_le_stateSupSum (h_dyad (φ n)) (α := [i]) (k := 1) (by simp)
          (w_dyad (φ n) s₀) c μ ν)
        (hw_sup_ord 1 (φ n) s₀ hI_nonempty)
  have hW_init0 : ∀ (x : Vec3) (μ ν : Fin 4),
      W_cont (mkSpacetimePt4 s₀ x) 0 μ ν = D.g_bar (mkSpacetimePt4 s₀ x) μ ν := by
    intro x μ ν
    have ht1 : Tendsto (fun n : ℕ => interpIdx ([], 0, μ, ν) (φ n) s₀ x)
        atTop (𝓝 (W_cont (mkSpacetimePt4 s₀ x) 0 μ ν)) := by
      dsimp only [W_cont, Matrix.of_apply]
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      exact hW_pt ([], 0, μ, ν) s₀ hI_nonempty x
    have ht2 := tendsto_trilinear_periodic_sample hP_pos (D.hg_bar_cd μ ν)
      (fun z k => congrFun (congrFun (D.hg_bar_per z k) μ) ν)
      s₀ (fun n => N_dyad (φ n)) (hh_dyad_tend.comp hφ_mono.tendsto_atTop)
      (u_seq := fun n m => w_dyad (φ n) s₀ m 0 μ ν)
      (fun n m => by rw [hw_init (φ n)]; dsimp only [gridWaveInit, Matrix.of_apply]; simp)
      (hBsup_pos 1).le (hw_d1_init 0 μ ν) x
    exact tendsto_nhds_unique ht1 ht2
  have hW_init1 : ∀ (x : Vec3) (μ ν : Fin 4),
      W_cont (mkSpacetimePt4 s₀ x) 1 μ ν =
        pderivE4 0 (fun q => D.g_bar q μ ν) (mkSpacetimePt4 s₀ x) := by
    intro x μ ν
    have ht1 : Tendsto (fun n : ℕ => interpIdx ([], 1, μ, ν) (φ n) s₀ x)
        atTop (𝓝 (W_cont (mkSpacetimePt4 s₀ x) 1 μ ν)) := by
      dsimp only [W_cont, Matrix.of_apply]
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      exact hW_pt ([], 1, μ, ν) s₀ hI_nonempty x
    have ht2 := tendsto_trilinear_periodic_sample hP_pos
      (contDiffOn_univ.mp (contDiffOn_pderivE4_top isOpen_univ (D.hg_bar_cd μ ν).contDiffOn 0))
      (hd_gbar_per 0 μ ν)
      s₀ (fun n => N_dyad (φ n)) (hh_dyad_tend.comp hφ_mono.tendsto_atTop)
      (u_seq := fun n m => w_dyad (φ n) s₀ m 1 μ ν)
      (fun n m => by rw [hw_init (φ n)]; dsimp only [gridWaveInit, Matrix.of_apply]; simp)
      (hBsup_pos 1).le (hw_d1_init 1 μ ν) x
    exact tendsto_nhds_unique ht1 ht2
  have hW_init_sp : ∀ (x : Vec3) (i : Fin 3) (μ ν : Fin 4),
      W_cont (mkSpacetimePt4 s₀ x) ⟨i.val + 2, by omega⟩ μ ν =
        pderivE4 (spatialIdx4 i) (fun q => D.g_bar q μ ν) (mkSpacetimePt4 s₀ x) := by
    intro x i μ ν
    have ht1 : Tendsto (fun n : ℕ => interpIdx ([], ⟨i.val + 2, by omega⟩, μ, ν) (φ n) s₀ x)
        atTop (𝓝 (W_cont (mkSpacetimePt4 s₀ x) ⟨i.val + 2, by omega⟩ μ ν)) := by
      dsimp only [W_cont, Matrix.of_apply]
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      exact hW_pt ([], ⟨i.val + 2, by omega⟩, μ, ν) s₀ hI_nonempty x
    have ht2 := tendsto_trilinear_periodic_sample hP_pos
      (contDiffOn_univ.mp
        (contDiffOn_pderivE4_top isOpen_univ (D.hg_bar_cd μ ν).contDiffOn (spatialIdx4 i)))
      (hd_gbar_per (spatialIdx4 i) μ ν)
      s₀ (fun n => N_dyad (φ n)) (hh_dyad_tend.comp hφ_mono.tendsto_atTop)
      (u_seq := fun n m => w_dyad (φ n) s₀ m ⟨i.val + 2, by omega⟩ μ ν)
      (fun n m => by
        rw [hw_init (φ n)]; dsimp only [gridWaveInit, Matrix.of_apply]
        have hne0 : (⟨i.val + 2, by omega⟩ : Fin 5) ≠ 0 := by intro h; cases h
        have hne1 : (⟨i.val + 2, by omega⟩ : Fin 5) ≠ 1 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hge2 : 2 ≤ (⟨i.val + 2, by omega⟩ : Fin 5).val := by dsimp; omega
        have hsub : (⟨(⟨i.val + 2, by omega⟩ : Fin 5).val - 2, by omega⟩ : Fin 3) = i := by
          ext; dsimp; omega
        simp only [hne0, hne1, hge2, hsub, ↓reduceIte, ↓reduceDIte])
      (hBsup_pos 1).le (hw_d1_init ⟨i.val + 2, by omega⟩ μ ν) x
    exact tendsto_nhds_unique ht1 ht2
  have hs₀_mem : ∀ x : Vec3, mkSpacetimePt4 s₀ x ∈ U_slab := fun x => by
    change (mkSpacetimePt4 s₀ x) 0 ∈ Ioo (s₀ - δ_life) (s₀ + δ_life)
    rw [mkSpacetimePt4_zero]; exact hs₀_in_Ioo
  have htip_mem : ∀ x : Vec3, mkSpacetimePt4 0 x ∈ U_slab := fun x => by
    change (mkSpacetimePt4 0 x) 0 ∈ Ioo (s₀ - δ_life) (s₀ + δ_life)
    rw [mkSpacetimePt4_zero]; exact h0_in_Ioo
  have hW_q_init : ∀ (x : Vec3) (i : Fin 3) (μ ν : Fin 4),
      W_cont (mkSpacetimePt4 s₀ x) ⟨i.val + 2, by omega⟩ μ ν =
        pderivE4 (spatialIdx4 i) (fun w => W_cont w 0 μ ν) (mkSpacetimePt4 s₀ x) := by
    intro x i μ ν
    rw [hW_init_sp x i μ ν]
    have hd1 := hasDerivAt_pderivE4_dir hU_open ((hW_cd 0 μ ν).of_le (by simp)) (hs₀_mem x) (spatialIdx4 i)
    have hd2 := hasDerivAt_pderivE4_dir isOpen_univ
      (((D.hg_bar_cd μ ν).contDiffOn).of_le (by simp)) (Set.mem_univ (mkSpacetimePt4 s₀ x)) (spatialIdx4 i)
    have hfn_eq : (fun r : ℝ => W_cont (mkSpacetimePt4 s₀ x + r • basisE4 (spatialIdx4 i)) 0 μ ν) =
        fun r : ℝ => D.g_bar (mkSpacetimePt4 s₀ x + r • basisE4 (spatialIdx4 i)) μ ν := by
      funext r
      have hsh : mkSpacetimePt4 s₀ x + r • basisE4 (spatialIdx4 i) =
          mkSpacetimePt4 s₀ (x + r • basisVec3 i) :=
        (mkSpacetimePt4_add_smul_spatial s₀ r x i).symm
      rw [hsh, hW_init0 (x + r • basisVec3 i) μ ν]
    rw [hfn_eq] at hd1
    exact hd2.unique hd1
  -- Recover `∂_0 g = W_cont · 1`, `∂_{i+1} g = W_cont · (2 + i)`, and `reducedRicci4 g P = 0`:
  obtain ⟨hp_eq, hq_eq, hred_zero⟩ :=
    reduced_ricci_zero_of_cont_wave_ode hδ_pos hP_cd hW_cd hW_sym hW_near hW_ode_pderiv hW_q_init
  let g : Sym2Field4 := fun z => W_cont z 0
  have hg_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U_slab :=
    fun μ ν => hW_cd 0 μ ν
  have hg_lorentz : IsLorentzianMetric4 g U_slab :=
    isLorentzianMetric4_of_near_etaMat4 (fun z hz => hW_sym z hz 0)
      (fun z hz => le_trans (hW_near z hz) (by norm_num))
  have hg_per : ∀ (z : SpacetimePt4) (k : Fin 3),
      g (z + (2 * D.P_box) • basisE4 (spatialIdx4 k)) = g z := by
    intro z k; ext μ ν
    dsimp only [g, W_cont, Matrix.of_apply]
    have hz0 : (z + (2 * D.P_box) • basisE4 (spatialIdx4 k)) 0 = z 0 := by
      simp [basisE4, spatialIdx4]
    have hzx : spatialPart4 (z + (2 * D.P_box) • basisE4 (spatialIdx4 k)) =
        spatialPart4 z + (2 * D.P_box) • basisVec3 k := by
      ext j
      have hsp_ap : ∀ (u : SpacetimePt4) (l : Fin 3), spatialPart4 u l = u (spatialIdx4 l) :=
        fun _ _ => rfl
      rw [hsp_ap]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec3_apply, basisE4, spatialIdx4]
      have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hjc with rfl | rfl | rfl <;> rcases hkc with rfl | rfl | rfl <;> simp
    rw [hz0, hzx, hW_per_all ([], 0, μ, ν) (z 0) (spatialPart4 z) k]
  have hg_init : ∀ x : Vec3, g (mkSpacetimePt4 s₀ x) = D.g_bar (mkSpacetimePt4 s₀ x) :=
    fun x => Matrix.ext fun μ ν => hW_init0 x μ ν
  have hdg_init : ∀ (x : Vec3) (a μ ν : Fin 4),
      pderivE4 a (fun w => g w μ ν) (mkSpacetimePt4 s₀ x) =
        pderivE4 a (fun w => D.g_bar w μ ν) (mkSpacetimePt4 s₀ x) := by
    intro x a μ ν
    by_cases ha0 : a = 0
    · subst ha0
      rw [hp_eq _ (hs₀_mem x) μ ν, hW_init1 x μ ν]
    · have hsp : a = spatialIdx4 ⟨a.val - 1, by omega⟩ := by ext; dsimp [spatialIdx4]; omega
      rw [hsp, hq_eq _ (hs₀_mem x) ⟨a.val - 1, by omega⟩ μ ν,
        hW_init_sp x ⟨a.val - 1, by omega⟩ μ ν]
  exact ⟨{
    δ_life := δ_life
    s₀ := s₀
    hδ_pos := hδ_pos
    hδ_le_ru := hδ_le_ru
    hs₀_neg := hs₀_neg
    hs₀_ge_half_δ := hs₀_ge_half
    hs₀_ge_ru := hs₀_ge_ru
    U_slab := U_slab
    hU_slab_def := rfl
    hU_slab_open := hU_open
    hs₀_mem := hs₀_mem
    htip_mem := htip_mem
    g := g
    hg_cd := hg_cd
    hg_lorentz := hg_lorentz
    hg_near_mink := hW_near
    hg_per := hg_per
    hg_init := hg_init
    hdg_init := hdg_init
    hg_reduced_ricci := hred_zero
  }, rfl, rfl⟩

/-- **Stage IIIb Main Existence Theorem (`exists_periodic_reduced_wave_near_tip`)**:
For every `D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A`, there exists a smooth (`C^∞`)
Lorentzian reduced Einstein wave solution `PeriodicReducedWaveData4 dev R Λ Φ W A D` across an
open spacetime slab covering both an initial slice `{z 0 = s₀}` (`s₀ < 0`) and `{z 0 = 0}`. -/
theorem exists_periodic_reduced_wave_near_tip {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) :
    Nonempty (PeriodicReducedWaveData4 dev R Λ Φ W A D) := by
  obtain ⟨δ_life, hδ_pos, _, hslice⟩ := exists_periodic_reduced_wave_at_slice D
  let s₀ : ℝ := - min (D.r_u / 4) (δ_life / 2)
  have hs₀_neg : s₀ < 0 := by
    dsimp only [s₀]
    linarith [lt_min (show 0 < D.r_u / 4 by linarith [D.hru_pos]) (half_pos hδ_pos)]
  obtain ⟨S, _, _⟩ := hslice s₀ hs₀_neg le_rfl
  exact ⟨S⟩

end TruthMines.VacuumShrinkingEndContinuation
