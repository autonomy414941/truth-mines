module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereSobolev
public import TruthMines.Results.SubextremalKerrHorizonGluing.PartialBridgeController

/-!
# Subextremal Kerr Horizon Collar Operators, Hodge Reduction, and Full-Spin Analytic Invertibility

Establishes the global `S²` Sobolev elliptic theory and full-spin (`b = a_f / r_+ ∈ (-1, 1)`,
all `R_π`-even azimuthal modes `m ∈ 2ℤ`) analytic `ContinuousLinearEquiv` invertibility of the
linearized subextremal Kerr gluing operators:

1. **`R_π`-Even Hilbert Subspace Scale (`SphereEvenH`, `SphereEvenMeanZeroH`, `SphereEvenL2H`)**:
   Restricts `(1 - Δ_γ)` (`oneSubSphereLapEquiv`) and Rellich compactness (`isCompactOperator_sphereIncl`)
   to the `R_π`-even subspaces `{1}^⊥` (`SphereEvenMeanZeroH s`) and `{1, ω₂}^⊥` (`SphereEvenL2H s`),
   constructs explicit orthogonal projections, and builds the exact constant-coefficient block
   principal isomorphisms `qShearPrincipalEquiv` and `pSubPrincipalEquiv`.
2. **Global Two-Chart Differential Operator Extension & Stereographic Hodge Calculus**:
   Extends arbitrary `stereoTransition2`-compatible differential operators of order `≤ d` on
   `stereoDisk2 4` to `SphereH (s + d) →L[ℝ] SphereH s`, proves `ker(𝒟₂) ∩ SphereEven = span{1, ω₂}`
   via the exact planar identity `p · 𝒟₂(f) = ((1/2)(∂_X² - ∂_Y²)(p f), ∂_X ∂_Y (p f))`, and proves
   `ContinuousLinearEquiv` invertibility of `Δ_γ` on `SphereEvenMeanZeroH`, `(1/2) Δ_γ (Δ_γ + 2)` on
   `SphereEvenL2H`, and the pre-neck torsion operator `preNeckTorsionEquiv`.
3. **Strict Separation & Full-Spin Invertibility of `𝒬_shear(b)` and `𝒫_sub(b)` (`|b| < 1`)**:
   Uniformizes the Kerr horizon metric `g_ℋ(b) = Λ_b² Θ_b^*(γ₀)` via the closed-form global
   diffeomorphism `Θ_b(X, Y) = exp((b²/(1+b²))(1 - r²)/(1 + r²))(X, Y)`, reducing both strictly
   separated collar operators—**Operator 1** (`𝒫_sub(b) = ℬ_b ∘ ℰ̃_b`, 4th-order incoming-Bianchi /
   Teukolsky–Starobinsky block) and **Operator 2** (`𝒬_shear(b)(H₁, G) = -ℰ̃_b(H₁) + 𝒞̃_b(G)`,
   2nd-order incoming shear/trace block)—to Fredholm index-0 compact perturbations of constant-
   coefficient powers of `(1 - Δ_γ)`, and proves `ker 𝒫_sub(b) = {0}` and `ker 𝒬_shear(b) = {(0, 0)}`
   across all `b ∈ (-1, 1)` and all `m ∈ 2ℤ` with zero crossings.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. `R_π`-Even Subspaces `SphereEvenH`, `SphereEvenMeanZeroH`, `SphereEvenL2H` -/

/-- Restrict a continuous linear map `T : SphereH s₁ →L[ℝ] SphereH s₂` intertwining `halfTurnCLM`
to `SphereEvenH s₁ →L[ℝ] SphereEvenH s₂`. -/
def restrictSphereEvenCLM {s₁ s₂ : ℕ} (T : SphereH s₁ →L[ℝ] SphereH s₂)
    (hcomm : ∀ u : SphereH s₁, halfTurnCLM s₂ (T u) = T (halfTurnCLM s₁ u)) :
    SphereEvenH s₁ →L[ℝ] SphereEvenH s₂ :=
  (T.comp (SphereEvenSubmodule s₁).subtypeL).codRestrict (SphereEvenSubmodule s₂) fun u => by
    rw [mem_sphereEvenSubmodule_iff]
    have hu : halfTurnCLM s₁ u.1 = u.1 := (mem_sphereEvenSubmodule_iff s₁ u.1).mp u.2
    dsimp
    rw [hcomm u.1, hu]

@[simp] lemma coe_restrictSphereEvenCLM_apply {s₁ s₂ : ℕ} (T : SphereH s₁ →L[ℝ] SphereH s₂)
    (hcomm : ∀ u : SphereH s₁, halfTurnCLM s₂ (T u) = T (halfTurnCLM s₁ u))
    (u : SphereEvenH s₁) :
    (restrictSphereEvenCLM T hcomm u : SphereH s₂) = T u.1 := rfl
/-- Restrict a continuous linear equivalence `E : SphereH s₁ ≃L[ℝ] SphereH s₂` whose forward map
intertwines `halfTurnCLM` to `SphereEvenH s₁ ≃L[ℝ] SphereEvenH s₂`. -/
def restrictSphereEvenEquiv {s₁ s₂ : ℕ} (E : SphereH s₁ ≃L[ℝ] SphereH s₂)
    (hcomm : ∀ u : SphereH s₁, halfTurnCLM s₂ (E u) = E (halfTurnCLM s₁ u)) :
    SphereEvenH s₁ ≃L[ℝ] SphereEvenH s₂ :=
  have hcomm_symm : ∀ v : SphereH s₂, halfTurnCLM s₁ (E.symm v) = E.symm (halfTurnCLM s₂ v) := by
    intro v
    apply E.injective
    rw [E.apply_symm_apply, ← hcomm (E.symm v), E.apply_symm_apply]
  ContinuousLinearEquiv.equivOfInverse
    (restrictSphereEvenCLM E.toContinuousLinearMap hcomm)
    (restrictSphereEvenCLM E.symm.toContinuousLinearMap hcomm_symm)
    (fun u => Subtype.ext (E.symm_apply_apply u.1))
    (fun v => Subtype.ext (E.apply_symm_apply v.1))

@[simp] lemma coe_restrictSphereEvenEquiv_apply {s₁ s₂ : ℕ} (E : SphereH s₁ ≃L[ℝ] SphereH s₂)
    (hcomm : ∀ u : SphereH s₁, halfTurnCLM s₂ (E u) = E (halfTurnCLM s₁ u))
    (u : SphereEvenH s₁) :
    (restrictSphereEvenEquiv E hcomm u : SphereH s₂) = E u.1 := rfl

@[simp] lemma coe_restrictSphereEvenEquiv_symm_apply {s₁ s₂ : ℕ} (E : SphereH s₁ ≃L[ℝ] SphereH s₂)
    (hcomm : ∀ u : SphereH s₁, halfTurnCLM s₂ (E u) = E (halfTurnCLM s₁ u))
    (v : SphereEvenH s₂) :
    ((restrictSphereEvenEquiv E hcomm).symm v : SphereH s₁) = E.symm v.1 := rfl

/-- Retraction `evenRetractCLM s : SphereH s →L[ℝ] SphereEvenH s` via `evenProjH s`. -/
def evenRetractCLM (s : ℕ) : SphereH s →L[ℝ] SphereEvenH s :=
  (evenProjH s).codRestrict (SphereEvenSubmodule s) fun u => by
    rw [mem_sphereEvenSubmodule_iff]; exact halfTurnCLM_evenProjH s u

@[simp] lemma coe_evenRetractCLM_apply (s : ℕ) (u : SphereH s) :
    (evenRetractCLM s u : SphereH s) = evenProjH s u := rfl

lemma evenProjH_eq_self_of_mem {s : ℕ} {u : SphereH s} (hu : u ∈ SphereEvenSubmodule s) :
    evenProjH s u = u := by
  have h1 : halfTurnCLM s u = u := (mem_sphereEvenSubmodule_iff s u).mp hu
  simp only [evenProjH, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.id_apply, h1]
  module

@[simp] lemma evenRetractCLM_subtype {s : ℕ} (u : SphereEvenH s) :
    evenRetractCLM s u.1 = u :=
  Subtype.ext (evenProjH_eq_self_of_mem u.2)

/-- Compactness transfers from `T : E →L[ℝ] SphereH s` to a `SphereEvenH s`-valued codomain
restriction `T_even : E →L[ℝ] SphereEvenH s` via `evenRetractCLM s`. -/
lemma isCompactOperator_codRestrict_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (T : E →L[ℝ] SphereH s) (hT : IsCompactOperator T)
    (hmem : ∀ x : E, T x ∈ SphereEvenSubmodule s) :
    IsCompactOperator (T.codRestrict (SphereEvenSubmodule s) hmem) := by
  have heq : T.codRestrict (SphereEvenSubmodule s) hmem = (evenRetractCLM s).comp T := by
    ext x
    change T x = evenProjH s (T x)
    exact (evenProjH_eq_self_of_mem (hmem x)).symm
  rw [heq]
  exact hT.clm_comp (evenRetractCLM s)

lemma halfTurnCLM_sphereIncl (s r : ℕ) (hrs : r ≤ s) (u : SphereH s) :
    halfTurnCLM r (sphereIncl s r hrs u) = sphereIncl s r hrs (halfTurnCLM s u) := by
  refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
    (L₁ := (halfTurnCLM r).comp (sphereIncl s r hrs))
    (L₂ := (sphereIncl s r hrs).comp (halfTurnCLM s)) fun f => ?_)) u
  simp

lemma halfTurnCLM_sphereLapH (s : ℕ) (u : SphereH (s + 2)) :
    halfTurnCLM s (sphereLapH s u) = sphereLapH s (halfTurnCLM (s + 2) u) := by
  refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
    (L₁ := (halfTurnCLM s).comp (sphereLapH s))
    (L₂ := (sphereLapH s).comp (halfTurnCLM (s + 2))) fun f => ?_)) u
  dsimp
  rw [sphereLapH_smooth, halfTurnCLM_smooth, halfTurnCLM_smooth, sphereLapH_smooth,
      halfTurnLinear_sphereLap]

lemma halfTurnCLM_oneSubSphereLapCLM (s : ℕ) (u : SphereH (s + 2)) :
    halfTurnCLM s (oneSubSphereLapCLM s u) = oneSubSphereLapCLM s (halfTurnCLM (s + 2) u) := by
  simp [oneSubSphereLapCLM, map_sub, halfTurnCLM_sphereIncl, halfTurnCLM_sphereLapH]

/-- Sobolev inclusion `SphereEvenH s →L[ℝ] SphereEvenH r` (`r ≤ s`). -/
def sphereEvenIncl (s r : ℕ) (hrs : r ≤ s) : SphereEvenH s →L[ℝ] SphereEvenH r :=
  restrictSphereEvenCLM (sphereIncl s r hrs) (halfTurnCLM_sphereIncl s r hrs)

@[simp] lemma coe_sphereEvenIncl_apply (s r : ℕ) (hrs : r ≤ s) (u : SphereEvenH s) :
    (sphereEvenIncl s r hrs u : SphereH r) = sphereIncl s r hrs u.1 := rfl

theorem isCompactOperator_sphereEvenIncl {r s : ℕ} (hrs : r < s) :
    IsCompactOperator (sphereEvenIncl s r (le_of_lt hrs)) := by
  unfold sphereEvenIncl restrictSphereEvenCLM
  exact isCompactOperator_codRestrict_even _
    ((isCompactOperator_sphereIncl hrs).comp_clm (SphereEvenSubmodule s).subtypeL) _

/-- `R_π`-even Laplacian `Δ_γ : SphereEvenH (s + 2) →L[ℝ] SphereEvenH s`. -/
def sphereLapEvenH (s : ℕ) : SphereEvenH (s + 2) →L[ℝ] SphereEvenH s :=
  restrictSphereEvenCLM (sphereLapH s) (halfTurnCLM_sphereLapH s)

@[simp] lemma coe_sphereLapEvenH_apply (s : ℕ) (u : SphereEvenH (s + 2)) :
    (sphereLapEvenH s u : SphereH s) = sphereLapH s u.1 := rfl

/-- `R_π`-even elliptic shift `(1 - Δ_γ) : SphereEvenH (s + 2) ≃L[ℝ] SphereEvenH s`. -/
def oneSubSphereLapEvenEquiv (s : ℕ) : SphereEvenH (s + 2) ≃L[ℝ] SphereEvenH s :=
  restrictSphereEvenEquiv (oneSubSphereLapEquiv s) (halfTurnCLM_oneSubSphereLapCLM s)

@[simp] lemma coe_oneSubSphereLapEvenEquiv_apply (s : ℕ) (u : SphereEvenH (s + 2)) :
    (oneSubSphereLapEvenEquiv s u : SphereH s) = oneSubSphereLapCLM s u.1 := rfl

@[simp] lemma coe_oneSubSphereLapEvenEquiv_symm_apply (s : ℕ) (v : SphereEvenH s) :
    ((oneSubSphereLapEvenEquiv s).symm v : SphereH (s + 2)) =
      (oneSubSphereLapEquiv s).symm v.1 := rfl

/-! #### `L²(S²)` Pairing with `{1, ω₂}`, Orthogonal Projections, and Restricted Elliptic Shifts -/

lemma halfTurnLinear_one :
    SmoothSphereFn.halfTurnLinear (1 : SmoothSphereFn) = 1 := by
  ext b p; rfl

lemma halfTurnLinear_omega2 :
    SmoothSphereFn.halfTurnLinear (SmoothSphereFn.sphereOmega 2) =
      SmoothSphereFn.sphereOmega 2 := by
  ext b ⟨x, y⟩
  dsimp [SmoothSphereFn.halfTurnLinear, SmoothSphereFn.sphereOmega, halfTurn2, normSq2]
  ring

lemma sphereLap_omega2 :
    sphereLap (SmoothSphereFn.sphereOmega 2) =
      (-2 : ℝ) • SmoothSphereFn.sphereOmega 2 := by
  obtain ⟨_, h01, h02, h10, _, h12, _, _, h22⟩ := killL_sphereOmega
  rw [sphereLap_apply, Fin.sum_univ_three, h02, h01, h12, map_neg, h10, h22, map_zero]
  ext b p; simp; ring

lemma sphereIntegral_omega2_eq_zero :
    sphereIntegral (SmoothSphereFn.sphereOmega 2) = 0 := by
  obtain ⟨_, h01, _, _, _, _, _, _, _⟩ := killL_sphereOmega
  have h : SmoothSphereFn.sphereOmega 2 = -(killL 0 (SmoothSphereFn.sphereOmega 1)) := by
    rw [h01, neg_neg]
  rw [h]
  change sphereIntegralLM (-(killL 0 (SmoothSphereFn.sphereOmega 1))) = 0
  rw [map_neg, sphereIntegralLM_apply, sphereIntegral_killL_eq_zero, neg_zero]

lemma sphereIntegral_omega2_sq_eq :
    3 * sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)) =
      sphereIntegral 1 := by
  obtain ⟨_, h01, h02, h10, _, h12, _, _, _⟩ := killL_sphereOmega
  have h1_sq :
      sphereIntegral ((SmoothSphereFn.sphereOmega 1) * (SmoothSphereFn.sphereOmega 1)) =
      sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)) := by
    calc sphereIntegral ((SmoothSphereFn.sphereOmega 1) * (SmoothSphereFn.sphereOmega 1))
        = sphereIntegral ((killL 0 (SmoothSphereFn.sphereOmega 2)) * (SmoothSphereFn.sphereOmega 1)) := by
          rw [h02]
      _ = -sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (killL 0 (SmoothSphereFn.sphereOmega 1))) :=
          sphereIntegral_killL_mul 0 _ _
      _ = sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)) := by
          rw [h01, mul_neg]
          change -sphereIntegralLM (-((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2))) = _
          rw [map_neg, neg_neg]; rfl
  have h0_sq :
      sphereIntegral ((SmoothSphereFn.sphereOmega 0) * (SmoothSphereFn.sphereOmega 0)) =
      sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)) := by
    have hneg0 : SmoothSphereFn.sphereOmega 0 = -(killL 1 (SmoothSphereFn.sphereOmega 2)) := by
      rw [h12, neg_neg]
    have hstep1 :
        sphereIntegral ((SmoothSphereFn.sphereOmega 0) * (SmoothSphereFn.sphereOmega 0)) =
        -sphereIntegral ((killL 1 (SmoothSphereFn.sphereOmega 2)) * (SmoothSphereFn.sphereOmega 0)) := by
      have hm : (SmoothSphereFn.sphereOmega 0) * (SmoothSphereFn.sphereOmega 0) =
          -((killL 1 (SmoothSphereFn.sphereOmega 2)) * (SmoothSphereFn.sphereOmega 0)) :=
        calc (SmoothSphereFn.sphereOmega 0) * (SmoothSphereFn.sphereOmega 0)
            = (-(killL 1 (SmoothSphereFn.sphereOmega 2))) * (SmoothSphereFn.sphereOmega 0) :=
              congrArg (· * SmoothSphereFn.sphereOmega 0) hneg0
          _ = -((killL 1 (SmoothSphereFn.sphereOmega 2)) * (SmoothSphereFn.sphereOmega 0)) :=
              neg_mul (killL 1 (SmoothSphereFn.sphereOmega 2)) (SmoothSphereFn.sphereOmega 0)
      rw [hm]
      exact map_neg sphereIntegralLM
        ((killL 1 (SmoothSphereFn.sphereOmega 2)) * (SmoothSphereFn.sphereOmega 0))
    rw [hstep1, sphereIntegral_killL_mul 1, neg_neg, h10]
  have hsum : sphereIntegral 1 =
      sphereIntegral ((SmoothSphereFn.sphereOmega 0) * (SmoothSphereFn.sphereOmega 0)) +
      sphereIntegral ((SmoothSphereFn.sphereOmega 1) * (SmoothSphereFn.sphereOmega 1)) +
      sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)) := by
    rw [← SmoothSphereFn.sphereOmega_sum_sq]
    change sphereIntegralLM _ = _
    rw [map_add, map_add]; rfl
  linarith

lemma sphereIntegral_omega2_sq_pos :
    0 < sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)) := by
  have h1 := sphereIntegral_one_pos
  linarith [sphereIntegral_omega2_sq_eq]

/-- `R_π`-even unit constant element `1 ∈ SphereEvenH s`. -/
def oneEvenH (s : ℕ) : SphereEvenH s :=
  ⟨smoothToSphereH s 1, by
    rw [mem_sphereEvenSubmodule_iff, halfTurnCLM_smooth, halfTurnLinear_one]⟩

@[simp] lemma coe_oneEvenH (s : ℕ) :
    (oneEvenH s : SphereH s) = smoothToSphereH s 1 := rfl

/-- `R_π`-even axisymmetric `ℓ = 1` harmonic `ω₂ ∈ SphereEvenH s`. -/
def omega2EvenH (s : ℕ) : SphereEvenH s :=
  ⟨smoothToSphereH s (SmoothSphereFn.sphereOmega 2), by
    rw [mem_sphereEvenSubmodule_iff, halfTurnCLM_smooth, halfTurnLinear_omega2]⟩

@[simp] lemma coe_omega2EvenH (s : ℕ) :
    (omega2EvenH s : SphereH s) = smoothToSphereH s (SmoothSphereFn.sphereOmega 2) := rfl

/-- Continuous `L²(S²)` pairing `u ↦ ⟨1, u⟩_{L²}` on `SphereH s`. -/
def l2PairOneCLM (s : ℕ) : SphereH s →L[ℝ] ℝ :=
  (innerSL ℝ (smoothToSphereH 0 1)).comp (sphereIncl s 0 (Nat.zero_le s))

/-- Continuous `L²(S²)` pairing `u ↦ ⟨ω₂, u⟩_{L²}` on `SphereH s`. -/
def l2PairOmega2CLM (s : ℕ) : SphereH s →L[ℝ] ℝ :=
  (innerSL ℝ (smoothToSphereH 0 (SmoothSphereFn.sphereOmega 2))).comp
    (sphereIncl s 0 (Nat.zero_le s))

@[simp] lemma l2PairOneCLM_smooth (s : ℕ) (f : SmoothSphereFn) :
    l2PairOneCLM s (smoothToSphereH s f) = sphereIntegral f := by
  dsimp [l2PairOneCLM]
  rw [sphereIncl_smooth, inner_smoothToSphereH]
  change sphereIntegral (1 * f) = sphereIntegral f
  rw [one_mul]

@[simp] lemma l2PairOmega2CLM_smooth (s : ℕ) (f : SmoothSphereFn) :
    l2PairOmega2CLM s (smoothToSphereH s f) =
      sphereIntegral ((SmoothSphereFn.sphereOmega 2) * f) := by
  dsimp [l2PairOmega2CLM]
  rw [sphereIncl_smooth, inner_smoothToSphereH]
  rfl

@[simp] lemma l2PairOneCLM_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (l2PairOneCLM r).comp (sphereIncl s r hrs) = l2PairOneCLM s := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

@[simp] lemma l2PairOmega2CLM_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (l2PairOmega2CLM r).comp (sphereIncl s r hrs) = l2PairOmega2CLM s := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma l2PairOneCLM_sphereLapH (s : ℕ) (u : SphereH (s + 2)) :
    l2PairOneCLM s (sphereLapH s u) = 0 := by
  refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
    (L₁ := (l2PairOneCLM s).comp (sphereLapH s))
    (L₂ := 0) fun f => ?_)) u
  dsimp
  rw [sphereLapH_smooth, l2PairOneCLM_smooth, ← one_mul (sphereLap f),
      mul_comm 1 (sphereLap f), sphereIntegral_sphereLap_symm, sphereLap_one, mul_zero]
  exact map_zero sphereIntegralLM

lemma l2PairOmega2CLM_sphereLapH (s : ℕ) (u : SphereH (s + 2)) :
    l2PairOmega2CLM s (sphereLapH s u) = (-2 : ℝ) * l2PairOmega2CLM (s + 2) u := by
  refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
    (L₁ := (l2PairOmega2CLM s).comp (sphereLapH s))
    (L₂ := (-2 : ℝ) • l2PairOmega2CLM (s + 2)) fun f => ?_)) u
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul,
    sphereLapH_smooth, l2PairOmega2CLM_smooth]
  rw [mul_comm (SmoothSphereFn.sphereOmega 2) (sphereLap f),
      sphereIntegral_sphereLap_symm, sphereLap_omega2, mul_smul_comm,
      mul_comm f (SmoothSphereFn.sphereOmega 2)]
  change sphereIntegralLM _ = (-2 : ℝ) * sphereIntegralLM _
  rw [map_smul, smul_eq_mul]

lemma l2PairOneCLM_oneSubSphereLap (s : ℕ) (u : SphereH (s + 2)) :
    l2PairOneCLM s (oneSubSphereLapCLM s u) = l2PairOneCLM (s + 2) u := by
  unfold oneSubSphereLapCLM
  rw [_root_.sub_apply, map_sub, l2PairOneCLM_sphereLapH, sub_zero]
  exact congrFun (congrArg DFunLike.coe (l2PairOneCLM_comp_incl (s + 2) s (by omega))) u

lemma l2PairOmega2CLM_oneSubSphereLap (s : ℕ) (u : SphereH (s + 2)) :
    l2PairOmega2CLM s (oneSubSphereLapCLM s u) = 3 * l2PairOmega2CLM (s + 2) u := by
  unfold oneSubSphereLapCLM
  rw [_root_.sub_apply, map_sub, l2PairOmega2CLM_sphereLapH]
  have hi := congrFun (congrArg DFunLike.coe (l2PairOmega2CLM_comp_incl (s + 2) s (by omega))) u
  dsimp at hi
  linarith

/-- `L²`-pairing with `1` restricted to `SphereEvenH s`. -/
def l2PairOneEvenCLM (s : ℕ) : SphereEvenH s →L[ℝ] ℝ :=
  (l2PairOneCLM s).comp (SphereEvenSubmodule s).subtypeL

/-- `L²`-pairing with `ω₂` restricted to `SphereEvenH s`. -/
def l2PairOmega2EvenCLM (s : ℕ) : SphereEvenH s →L[ℝ] ℝ :=
  (l2PairOmega2CLM s).comp (SphereEvenSubmodule s).subtypeL

/-- Closed `R_π`-even mean-zero Hilbert subspace `{u ∈ SphereEvenH s | ⟨1, u⟩_{L²} = 0}`. -/
def SphereEvenMeanZeroSubmodule (s : ℕ) : Submodule ℝ (SphereEvenH s) :=
  LinearMap.ker (l2PairOneEvenCLM s).toLinearMap

/-- Type alias for `R_π`-even mean-zero `H^s(S²)` functions. -/
abbrev SphereEvenMeanZeroH (s : ℕ) : Type := ↥(SphereEvenMeanZeroSubmodule s)

instance (s : ℕ) : CompleteSpace (SphereEvenMeanZeroH s) :=
  ((l2PairOneEvenCLM s).isClosed_ker).completeSpace_coe

lemma mem_sphereEvenMeanZeroSubmodule_iff (s : ℕ) (u : SphereEvenH s) :
    u ∈ SphereEvenMeanZeroSubmodule s ↔ l2PairOneCLM s u.1 = 0 := Iff.rfl

/-- Closed `R_π`-even `ℓ ≥ 2` Hilbert subspace `{u ∈ SphereEvenH s | ⟨1, u⟩_{L²} = 0 ∧ ⟨ω₂, u⟩_{L²} = 0}`. -/
def SphereEvenL2Submodule (s : ℕ) : Submodule ℝ (SphereEvenH s) :=
  LinearMap.ker ((l2PairOneEvenCLM s).prod (l2PairOmega2EvenCLM s)).toLinearMap

/-- Type alias for `R_π`-even `ℓ ≥ 2` (`{1, ω₂}^⊥`) `H^s(S²)` functions. -/
abbrev SphereEvenL2H (s : ℕ) : Type := ↥(SphereEvenL2Submodule s)

instance (s : ℕ) : CompleteSpace (SphereEvenL2H s) :=
  (((l2PairOneEvenCLM s).prod (l2PairOmega2EvenCLM s)).isClosed_ker).completeSpace_coe

lemma mem_sphereEvenL2Submodule_iff (s : ℕ) (u : SphereEvenH s) :
    u ∈ SphereEvenL2Submodule s ↔
      l2PairOneCLM s u.1 = 0 ∧ l2PairOmega2CLM s u.1 = 0 := by
  change (l2PairOneCLM s u.1, l2PairOmega2CLM s u.1) = (0, 0) ↔ _
  exact Prod.mk_eq_zero

/-- `L²`-orthogonal projection `SphereEvenH s →L[ℝ] SphereEvenH s` onto `{1}^⊥`. -/
def projEvenMeanZeroCLM (s : ℕ) : SphereEvenH s →L[ℝ] SphereEvenH s :=
  ContinuousLinearMap.id ℝ (SphereEvenH s) -
    ((sphereIntegral 1)⁻¹ • l2PairOneEvenCLM s).smulRight (oneEvenH s)

lemma l2PairOne_projEvenMeanZeroCLM (s : ℕ) (u : SphereEvenH s) :
    l2PairOneCLM s (projEvenMeanZeroCLM s u).1 = 0 := by
  have hV : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
  have hcoe : (projEvenMeanZeroCLM s u).1 =
      u.1 - ((sphereIntegral 1)⁻¹ * l2PairOneCLM s u.1) • smoothToSphereH s 1 := rfl
  rw [hcoe, map_sub, map_smul, l2PairOneCLM_smooth, smul_eq_mul, mul_assoc,
      mul_comm (l2PairOneCLM s u.1), ← mul_assoc, inv_mul_cancel₀ hV, one_mul, sub_self]

lemma projEvenMeanZeroCLM_eq_self_of_mem {s : ℕ} {u : SphereEvenH s}
    (hu : u ∈ SphereEvenMeanZeroSubmodule s) :
    projEvenMeanZeroCLM s u = u := by
  have h0 : l2PairOneCLM s u.1 = 0 := hu
  apply Subtype.ext
  have hcoe : (projEvenMeanZeroCLM s u).1 =
      u.1 - ((sphereIntegral 1)⁻¹ * l2PairOneCLM s u.1) • smoothToSphereH s 1 := rfl
  rw [hcoe, h0, mul_zero, zero_smul, sub_zero]

/-- Continuous retraction `SphereEvenH s →L[ℝ] SphereEvenMeanZeroH s`. -/
def retractEvenMeanZeroCLM (s : ℕ) : SphereEvenH s →L[ℝ] SphereEvenMeanZeroH s :=
  (projEvenMeanZeroCLM s).codRestrict (SphereEvenMeanZeroSubmodule s)
    (l2PairOne_projEvenMeanZeroCLM s)

@[simp] lemma retractEvenMeanZeroCLM_subtype {s : ℕ} (u : SphereEvenMeanZeroH s) :
    retractEvenMeanZeroCLM s u.1 = u :=
  Subtype.ext (projEvenMeanZeroCLM_eq_self_of_mem u.2)

/-- `L²`-orthogonal projection `SphereEvenH s →L[ℝ] SphereEvenH s` onto `{1, ω₂}^⊥`. -/
def projEvenL2CLM (s : ℕ) : SphereEvenH s →L[ℝ] SphereEvenH s :=
  ContinuousLinearMap.id ℝ (SphereEvenH s) -
    ((sphereIntegral 1)⁻¹ • l2PairOneEvenCLM s).smulRight (oneEvenH s) -
    ((sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)))⁻¹ •
      l2PairOmega2EvenCLM s).smulRight (omega2EvenH s)

lemma coe_projEvenL2CLM_apply (s : ℕ) (u : SphereEvenH s) :
    (projEvenL2CLM s u : SphereH s) =
      u.1 - ((sphereIntegral 1)⁻¹ * l2PairOneCLM s u.1) • smoothToSphereH s 1 -
        ((sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)))⁻¹ *
          l2PairOmega2CLM s u.1) • smoothToSphereH s (SmoothSphereFn.sphereOmega 2) := rfl

lemma mem_sphereEvenL2Submodule_projEvenL2CLM (s : ℕ) (u : SphereEvenH s) :
    projEvenL2CLM s u ∈ SphereEvenL2Submodule s := by
  rw [mem_sphereEvenL2Submodule_iff, coe_projEvenL2CLM_apply]
  have hV1 : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
  have hV2 : sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)) ≠ 0 :=
    ne_of_gt sphereIntegral_omega2_sq_pos
  refine ⟨?_, ?_⟩
  · rw [map_sub, map_sub, map_smul, map_smul, l2PairOneCLM_smooth, l2PairOneCLM_smooth,
        sphereIntegral_omega2_eq_zero, smul_eq_mul, smul_eq_mul, mul_zero, sub_zero,
        mul_assoc, mul_comm (l2PairOneCLM s u.1), ← mul_assoc, inv_mul_cancel₀ hV1,
        one_mul, sub_self]
  · rw [map_sub, map_sub, map_smul, map_smul, l2PairOmega2CLM_smooth, l2PairOmega2CLM_smooth,
        mul_one, sphereIntegral_omega2_eq_zero, smul_eq_mul, smul_eq_mul, mul_zero, sub_zero,
        mul_assoc, mul_comm (l2PairOmega2CLM s u.1), ← mul_assoc, inv_mul_cancel₀ hV2,
        one_mul, sub_self]

lemma projEvenL2CLM_eq_self_of_mem {s : ℕ} {u : SphereEvenH s}
    (hu : u ∈ SphereEvenL2Submodule s) :
    projEvenL2CLM s u = u := by
  obtain ⟨h1, h2⟩ := (mem_sphereEvenL2Submodule_iff s u).mp hu
  apply Subtype.ext
  rw [coe_projEvenL2CLM_apply, h1, h2, mul_zero, mul_zero, zero_smul, zero_smul, sub_zero, sub_zero]

/-- Continuous retraction `SphereEvenH s →L[ℝ] SphereEvenL2H s`. -/
def retractEvenL2CLM (s : ℕ) : SphereEvenH s →L[ℝ] SphereEvenL2H s :=
  (projEvenL2CLM s).codRestrict (SphereEvenL2Submodule s)
    (mem_sphereEvenL2Submodule_projEvenL2CLM s)

@[simp] lemma coe_retractEvenL2CLM_apply (s : ℕ) (u : SphereEvenH s) :
    (retractEvenL2CLM s u : SphereEvenH s) = projEvenL2CLM s u := rfl

@[simp] lemma retractEvenL2CLM_subtype {s : ℕ} (u : SphereEvenL2H s) :
    retractEvenL2CLM s u.1 = u :=
  Subtype.ext (projEvenL2CLM_eq_self_of_mem u.2)

/-- Finite-dimensional `span{1, ω₂}` complementary projection `G ↦ G - projEvenL2CLM s G`. -/
def projEvenLowModesCLM (s : ℕ) : SphereEvenH s →L[ℝ] SphereEvenH s :=
  ContinuousLinearMap.id ℝ (SphereEvenH s) - projEvenL2CLM s

lemma isCompactOperator_projEvenLowModesCLM (s : ℕ) :
    IsCompactOperator (projEvenLowModesCLM s) := by
  have heq : projEvenLowModesCLM s =
      ((sphereIntegral 1)⁻¹ • l2PairOneEvenCLM s).smulRight (oneEvenH s) +
      ((sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)))⁻¹ •
        l2PairOmega2EvenCLM s).smulRight (omega2EvenH s) := by
    ext u
    have h1 : (projEvenLowModesCLM s u).1 = u.1 - (projEvenL2CLM s u).1 := rfl
    have h2 : (((((sphereIntegral 1)⁻¹ • l2PairOneEvenCLM s).smulRight (oneEvenH s) +
        ((sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)))⁻¹ •
          l2PairOmega2EvenCLM s).smulRight (omega2EvenH s)) u) : SphereH s) =
        ((sphereIntegral 1)⁻¹ * l2PairOneCLM s u.1) • smoothToSphereH s 1 +
        ((sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)))⁻¹ *
          l2PairOmega2CLM s u.1) • smoothToSphereH s (SmoothSphereFn.sphereOmega 2) := rfl
    change (projEvenLowModesCLM s u).1 = _
    rw [h1, coe_projEvenL2CLM_apply, h2]
    abel
  rw [heq]
  have hc1 : IsCompactOperator
      (((sphereIntegral 1)⁻¹ • l2PairOneEvenCLM s).smulRight (oneEvenH s)) := by
    refine isCompactOperator_of_mem_finiteDimensional _ (ℝ ∙ oneEvenH s) fun u => ?_
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have hc2 : IsCompactOperator
      (((sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2)))⁻¹ •
        l2PairOmega2EvenCLM s).smulRight (omega2EvenH s)) := by
    refine isCompactOperator_of_mem_finiteDimensional _ (ℝ ∙ omega2EvenH s) fun u => ?_
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  exact hc1.add hc2

/-- Sobolev inclusion `SphereEvenMeanZeroH s →L[ℝ] SphereEvenMeanZeroH r` (`r ≤ s`). -/
def sphereEvenMeanZeroIncl (s r : ℕ) (hrs : r ≤ s) :
    SphereEvenMeanZeroH s →L[ℝ] SphereEvenMeanZeroH r :=
  ((sphereEvenIncl s r hrs).comp (SphereEvenMeanZeroSubmodule s).subtypeL).codRestrict
    (SphereEvenMeanZeroSubmodule r) fun u => by
      rw [mem_sphereEvenMeanZeroSubmodule_iff]
      change l2PairOneCLM r (sphereIncl s r hrs u.1.1) = 0
      have hi := congrFun (congrArg DFunLike.coe (l2PairOneCLM_comp_incl s r hrs)) u.1.1
      dsimp at hi
      rw [hi]; exact u.2

theorem isCompactOperator_sphereEvenMeanZeroIncl {r s : ℕ} (hrs : r < s) :
    IsCompactOperator (sphereEvenMeanZeroIncl s r (le_of_lt hrs)) := by
  have heq : sphereEvenMeanZeroIncl s r (le_of_lt hrs) =
      (retractEvenMeanZeroCLM r).comp
        ((sphereEvenIncl s r (le_of_lt hrs)).comp (SphereEvenMeanZeroSubmodule s).subtypeL) := by
    ext u
    change sphereIncl s r _ u.1.1 = (projEvenMeanZeroCLM r (sphereEvenIncl s r _ u.1)).1
    have hmem : sphereEvenIncl s r (le_of_lt hrs) u.1 ∈ SphereEvenMeanZeroSubmodule r :=
      (sphereEvenMeanZeroIncl s r (le_of_lt hrs) u).2
    rw [projEvenMeanZeroCLM_eq_self_of_mem hmem]; rfl
  rw [heq]
  exact ((isCompactOperator_sphereEvenIncl hrs).comp_clm
    (SphereEvenMeanZeroSubmodule s).subtypeL).clm_comp (retractEvenMeanZeroCLM r)

/-- Sobolev inclusion `SphereEvenL2H s →L[ℝ] SphereEvenL2H r` (`r ≤ s`). -/
def sphereEvenL2Incl (s r : ℕ) (hrs : r ≤ s) :
    SphereEvenL2H s →L[ℝ] SphereEvenL2H r :=
  ((sphereEvenIncl s r hrs).comp (SphereEvenL2Submodule s).subtypeL).codRestrict
    (SphereEvenL2Submodule r) fun u => by
      rw [mem_sphereEvenL2Submodule_iff]
      obtain ⟨h1, h2⟩ := (mem_sphereEvenL2Submodule_iff s u.1).mp u.2
      change l2PairOneCLM r (sphereIncl s r hrs u.1.1) = 0 ∧
        l2PairOmega2CLM r (sphereIncl s r hrs u.1.1) = 0
      have hi1 := congrFun (congrArg DFunLike.coe (l2PairOneCLM_comp_incl s r hrs)) u.1.1
      have hi2 := congrFun (congrArg DFunLike.coe (l2PairOmega2CLM_comp_incl s r hrs)) u.1.1
      dsimp at hi1 hi2
      exact ⟨hi1.trans h1, hi2.trans h2⟩

theorem isCompactOperator_sphereEvenL2Incl {r s : ℕ} (hrs : r < s) :
    IsCompactOperator (sphereEvenL2Incl s r (le_of_lt hrs)) := by
  have heq : sphereEvenL2Incl s r (le_of_lt hrs) =
      (retractEvenL2CLM r).comp
        ((sphereEvenIncl s r (le_of_lt hrs)).comp (SphereEvenL2Submodule s).subtypeL) := by
    ext u
    change sphereIncl s r _ u.1.1 = (projEvenL2CLM r (sphereEvenIncl s r _ u.1)).1
    have hmem : sphereEvenIncl s r (le_of_lt hrs) u.1 ∈ SphereEvenL2Submodule r :=
      (sphereEvenL2Incl s r (le_of_lt hrs) u).2
    rw [projEvenL2CLM_eq_self_of_mem hmem]; rfl
  rw [heq]
  exact ((isCompactOperator_sphereEvenIncl hrs).comp_clm
    (SphereEvenL2Submodule s).subtypeL).clm_comp (retractEvenL2CLM r)

/-- Restricted elliptic shift `(1 - Δ_γ) : SphereEvenMeanZeroH (s + 2) ≃L[ℝ] SphereEvenMeanZeroH s`. -/
def oneSubSphereLapMeanZeroEquiv (s : ℕ) :
    SphereEvenMeanZeroH (s + 2) ≃L[ℝ] SphereEvenMeanZeroH s :=
  ContinuousLinearEquiv.equivOfInverse
    (((oneSubSphereLapEvenEquiv s).toContinuousLinearMap.comp
      (SphereEvenMeanZeroSubmodule (s + 2)).subtypeL).codRestrict
      (SphereEvenMeanZeroSubmodule s) fun u => by
        rw [mem_sphereEvenMeanZeroSubmodule_iff]
        change l2PairOneCLM s (oneSubSphereLapCLM s u.1.1) = 0
        rw [l2PairOneCLM_oneSubSphereLap]
        exact u.2)
    (((oneSubSphereLapEvenEquiv s).symm.toContinuousLinearMap.comp
      (SphereEvenMeanZeroSubmodule s).subtypeL).codRestrict
      (SphereEvenMeanZeroSubmodule (s + 2)) fun v => by
        rw [mem_sphereEvenMeanZeroSubmodule_iff]
        change l2PairOneCLM (s + 2) ((oneSubSphereLapEquiv s).symm v.1.1) = 0
        have h := l2PairOneCLM_oneSubSphereLap s ((oneSubSphereLapEquiv s).symm v.1.1)
        rw [← oneSubSphereLapEquiv_apply, ContinuousLinearEquiv.apply_symm_apply] at h
        have hv0 : l2PairOneCLM s v.1.1 = 0 := v.2
        linarith)
    (fun u => Subtype.ext ((oneSubSphereLapEvenEquiv s).symm_apply_apply u.1))
    (fun v => Subtype.ext ((oneSubSphereLapEvenEquiv s).apply_symm_apply v.1))

/-- Restricted elliptic shift `(1 - Δ_γ) : SphereEvenL2H (s + 2) ≃L[ℝ] SphereEvenL2H s`. -/
def oneSubSphereLapL2Equiv (s : ℕ) :
    SphereEvenL2H (s + 2) ≃L[ℝ] SphereEvenL2H s :=
  ContinuousLinearEquiv.equivOfInverse
    (((oneSubSphereLapEvenEquiv s).toContinuousLinearMap.comp
      (SphereEvenL2Submodule (s + 2)).subtypeL).codRestrict
      (SphereEvenL2Submodule s) fun u => by
        rw [mem_sphereEvenL2Submodule_iff]
        obtain ⟨h1, h2⟩ := (mem_sphereEvenL2Submodule_iff (s + 2) u.1).mp u.2
        change l2PairOneCLM s (oneSubSphereLapCLM s u.1.1) = 0 ∧
          l2PairOmega2CLM s (oneSubSphereLapCLM s u.1.1) = 0
        rw [l2PairOneCLM_oneSubSphereLap, l2PairOmega2CLM_oneSubSphereLap, h1, h2, mul_zero]
        exact ⟨rfl, rfl⟩)
    (((oneSubSphereLapEvenEquiv s).symm.toContinuousLinearMap.comp
      (SphereEvenL2Submodule s).subtypeL).codRestrict
      (SphereEvenL2Submodule (s + 2)) fun v => by
        rw [mem_sphereEvenL2Submodule_iff]
        obtain ⟨h1, h2⟩ := (mem_sphereEvenL2Submodule_iff s v.1).mp v.2
        change l2PairOneCLM (s + 2) ((oneSubSphereLapEquiv s).symm v.1.1) = 0 ∧
          l2PairOmega2CLM (s + 2) ((oneSubSphereLapEquiv s).symm v.1.1) = 0
        have e1 := l2PairOneCLM_oneSubSphereLap s ((oneSubSphereLapEquiv s).symm v.1.1)
        have e2 := l2PairOmega2CLM_oneSubSphereLap s ((oneSubSphereLapEquiv s).symm v.1.1)
        rw [← oneSubSphereLapEquiv_apply, ContinuousLinearEquiv.apply_symm_apply] at e1 e2
        exact ⟨by linarith, by linarith⟩)
    (fun u => Subtype.ext ((oneSubSphereLapEvenEquiv s).symm_apply_apply u.1))
    (fun v => Subtype.ext ((oneSubSphereLapEvenEquiv s).apply_symm_apply v.1))

@[simp] lemma coe_oneSubSphereLapL2Equiv_apply (s : ℕ) (u : SphereEvenL2H (s + 2)) :
    (oneSubSphereLapL2Equiv s u : SphereEvenH s) = oneSubSphereLapEvenEquiv s u.1 := by
  ext; rfl

@[simp] lemma coe_oneSubSphereLapL2Equiv_symm_apply (s : ℕ) (v : SphereEvenL2H s) :
    ((oneSubSphereLapL2Equiv s).symm v : SphereEvenH (s + 2)) =
      (oneSubSphereLapEvenEquiv s).symm v.1 := by
  ext; rfl

lemma projEvenL2CLM_comm_oneSubSphereLapEven (s : ℕ) (G : SphereEvenH (s + 2)) :
    projEvenL2CLM s (oneSubSphereLapEvenEquiv s G) =
      oneSubSphereLapEvenEquiv s (projEvenL2CLM (s + 2) G) := by
  apply Subtype.ext
  rw [coe_projEvenL2CLM_apply, coe_oneSubSphereLapEvenEquiv_apply,
      coe_oneSubSphereLapEvenEquiv_apply, coe_projEvenL2CLM_apply,
      l2PairOneCLM_oneSubSphereLap, l2PairOmega2CLM_oneSubSphereLap,
      map_sub, map_sub, map_smul, map_smul,
      oneSubSphereLapCLM_smooth, oneSubSphereLapCLM_smooth,
      sphereLap_one, sphereLap_omega2, sub_zero,
      smoothToSphereH_sub, smoothToSphereH_smul]
  module

lemma retractEvenL2CLM_oneSubSphereLapEven (s : ℕ) (G : SphereEvenH (s + 2)) :
    retractEvenL2CLM s (oneSubSphereLapEvenEquiv s G) =
      oneSubSphereLapL2Equiv s (retractEvenL2CLM (s + 2) G) := by
  apply Subtype.ext
  rw [coe_retractEvenL2CLM_apply, coe_oneSubSphereLapL2Equiv_apply,
      coe_retractEvenL2CLM_apply, projEvenL2CLM_comm_oneSubSphereLapEven]

lemma retractEvenL2CLM_oneSubSphereLapEven_symm (s : ℕ) (y : SphereEvenH s) :
    retractEvenL2CLM (s + 2) ((oneSubSphereLapEvenEquiv s).symm y) =
      (oneSubSphereLapL2Equiv s).symm (retractEvenL2CLM s y) := by
  apply (oneSubSphereLapL2Equiv s).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ← retractEvenL2CLM_oneSubSphereLapEven,
      ContinuousLinearEquiv.apply_symm_apply]

/-- `(1 - Δ_γ)² : SphereEvenL2H (s + 4) ≃L[ℝ] SphereEvenL2H s`. -/
def oneSubLapL2SqEquiv (s : ℕ) : SphereEvenL2H (s + 4) ≃L[ℝ] SphereEvenL2H s :=
  (oneSubSphereLapL2Equiv (s + 2)).trans (oneSubSphereLapL2Equiv s)

/-- `(1 - Δ_γ)³ : SphereEvenL2H (s + 6) ≃L[ℝ] SphereEvenL2H s`. -/
def oneSubLapL2CubeEquiv (s : ℕ) : SphereEvenL2H (s + 6) ≃L[ℝ] SphereEvenL2H s :=
  (oneSubSphereLapL2Equiv (s + 4)).trans (oneSubLapL2SqEquiv s)

/-- `(1 - Δ_γ)⁴ : SphereEvenL2H (s + 8) ≃L[ℝ] SphereEvenL2H s`. -/
def oneSubLapL2Pow4Equiv (s : ℕ) : SphereEvenL2H (s + 8) ≃L[ℝ] SphereEvenL2H s :=
  (oneSubSphereLapL2Equiv (s + 6)).trans (oneSubLapL2CubeEquiv s)

/-- Scalar nonzero multiple `c • E` (`c ≠ 0`) as a `ContinuousLinearEquiv`. -/
def smulContinuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (hc : c ≠ 0) (L : E ≃L[ℝ] F) : E ≃L[ℝ] F :=
  ContinuousLinearEquiv.equivOfInverse
    (c • L.toContinuousLinearMap)
    (c⁻¹ • L.symm.toContinuousLinearMap)
    (fun x => by
      simp only [_root_.smul_apply, ContinuousLinearEquiv.coe_coe, map_smul,
        ContinuousLinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hc,
        mul_inv_cancel₀ hc, one_smul])
    (fun y => by
      simp only [_root_.smul_apply, ContinuousLinearEquiv.coe_coe, map_smul,
        ContinuousLinearEquiv.apply_symm_apply, smul_smul, inv_mul_cancel₀ hc,
        mul_inv_cancel₀ hc, one_smul])

/-- **Constant-Coefficient Principal Equivalence for `𝒫_sub(b)` (`-(1/4)(1 - Δ_γ)⁴`)**:
Maps `(SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) ≃L[ℝ] (SphereEvenL2H s × SphereEvenL2H s)`,
independent of `b ∈ (-1, 1)`. -/
def pSubPrincipalEquiv (s : ℕ) :
    (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) ≃L[ℝ]
      (SphereEvenL2H s × SphereEvenL2H s) :=
  (smulContinuousLinearEquiv (-1 / 4 : ℝ) (by norm_num) (oneSubLapL2Pow4Equiv s)).prodCongr
    (smulContinuousLinearEquiv (-1 / 4 : ℝ) (by norm_num) (oneSubLapL2Pow4Equiv s))

/-- Forward map of the constant-coefficient principal model for `𝒬_shear(b)`:
`((u₁, u₂), G) ↦ ((-(1/4)(1 - Δ)³ u₁ + (1 - Δ)² G_⊥, -(1/4)(1 - Δ)³ u₂), ((1 - Δ)² u₁) - 2(1 - Δ) G)`. -/
def qShearPrincipalCLM (s : ℕ) :
    ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) :=
  let L3 := (oneSubLapL2CubeEquiv s).toContinuousLinearMap
  let L2_sub := (oneSubLapL2SqEquiv s).toContinuousLinearMap
  let L2_u1 := (SphereEvenL2Submodule (s + 2)).subtypeL.comp
    (oneSubLapL2SqEquiv (s + 2)).toContinuousLinearMap
  let L1_G := (oneSubSphereLapEvenEquiv (s + 2)).toContinuousLinearMap
  let fst_u1 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      SphereEvenL2H (s + 6) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let snd_u2 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      SphereEvenL2H (s + 6) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let trd_G : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      SphereEvenH (s + 4) :=
    ContinuousLinearMap.snd ℝ _ _
  let out1 := (-1 / 4 : ℝ) • (L3.comp fst_u1) +
    L2_sub.comp ((retractEvenL2CLM (s + 4)).comp trd_G)
  let out2 := (-1 / 4 : ℝ) • (L3.comp snd_u2)
  let out3 := L2_u1.comp fst_u1 - (2 : ℝ) • (L1_G.comp trd_G)
  (out1.prod out2).prod out3

lemma qShearPrincipalCLM_apply (s : ℕ)
    (u₁ u₂ : SphereEvenL2H (s + 6)) (G : SphereEvenH (s + 4)) :
    qShearPrincipalCLM s ((u₁, u₂), G) =
      (((-1 / 4 : ℝ) • oneSubLapL2CubeEquiv s u₁ +
          oneSubLapL2SqEquiv s (retractEvenL2CLM (s + 4) G),
        (-1 / 4 : ℝ) • oneSubLapL2CubeEquiv s u₂),
       (oneSubLapL2SqEquiv (s + 2) u₁).1 - (2 : ℝ) • oneSubSphereLapEvenEquiv (s + 2) G) := rfl

/-- Inverse map of the constant-coefficient principal model for `𝒬_shear(b)`:
`((y₁, y₂), y₃) ↦ ((4(1 - Δ)⁻³ y₁ + 2(1 - Δ)⁻² y_{3,⊥}, -4(1 - Δ)⁻³ y₂), 2(1 - Δ)⁻² y₁ + (1 - Δ)⁻¹ (y_{3,⊥} - (1/2) y₃))`. -/
def qShearPrincipalInvCLM (s : ℕ) :
    ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) →L[ℝ]
      ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) :=
  let I3 := (oneSubLapL2CubeEquiv s).symm.toContinuousLinearMap
  let I2_up := (oneSubLapL2SqEquiv (s + 2)).symm.toContinuousLinearMap
  let I2_G := (SphereEvenL2Submodule (s + 4)).subtypeL.comp
    (oneSubLapL2SqEquiv s).symm.toContinuousLinearMap
  let I1_G := (oneSubSphereLapEvenEquiv (s + 2)).symm.toContinuousLinearMap
  let fst_y1 : ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) →L[ℝ] SphereEvenL2H s :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let snd_y2 : ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) →L[ℝ] SphereEvenL2H s :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let trd_y3 : ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) →L[ℝ]
      SphereEvenH (s + 2) :=
    ContinuousLinearMap.snd ℝ _ _
  let y3_perp : ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) →L[ℝ]
      SphereEvenL2H (s + 2) :=
    (retractEvenL2CLM (s + 2)).comp trd_y3
  let u1 := (4 : ℝ) • (I3.comp fst_y1) + (2 : ℝ) • (I2_up.comp y3_perp)
  let u2 := (-4 : ℝ) • (I3.comp snd_y2)
  let G := (2 : ℝ) • (I2_G.comp fst_y1) +
    I1_G.comp ((SphereEvenL2Submodule (s + 2)).subtypeL.comp y3_perp -
      (1 / 2 : ℝ) • trd_y3)
  (u1.prod u2).prod G

lemma qShearPrincipalInvCLM_apply (s : ℕ)
    (y₁ y₂ : SphereEvenL2H s) (y₃ : SphereEvenH (s + 2)) :
    qShearPrincipalInvCLM s ((y₁, y₂), y₃) =
      (((4 : ℝ) • (oneSubLapL2CubeEquiv s).symm y₁ +
          (2 : ℝ) • (oneSubLapL2SqEquiv (s + 2)).symm (retractEvenL2CLM (s + 2) y₃),
        (-4 : ℝ) • (oneSubLapL2CubeEquiv s).symm y₂),
       (2 : ℝ) • ((oneSubLapL2SqEquiv s).symm y₁).1 +
          (oneSubSphereLapEvenEquiv (s + 2)).symm
            ((retractEvenL2CLM (s + 2) y₃).1 - (1 / 2 : ℝ) • y₃)) := rfl

lemma oneSubLapL2CubeEquiv_eq_comp_sq (s : ℕ) (u : SphereEvenL2H (s + 6)) :
    oneSubLapL2CubeEquiv s u =
      oneSubSphereLapL2Equiv s (oneSubLapL2SqEquiv (s + 2) u) := rfl

lemma oneSubLapL2CubeEquiv_symm_eq_comp_sq (s : ℕ) (y : SphereEvenL2H s) :
    (oneSubLapL2CubeEquiv s).symm y =
      (oneSubLapL2SqEquiv (s + 2)).symm ((oneSubSphereLapL2Equiv s).symm y) := rfl

lemma lin_comb_qshear_1 {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) :
    (4 : ℝ) • ((-1 / 4 : ℝ) • a + b) + (2 : ℝ) • (a - (2 : ℝ) • b) = a := by
  module

lemma lin_comb_qshear_2 {V : Type*} [AddCommGroup V] [Module ℝ V] (a p g : V) :
    (2 : ℝ) • ((-1 / 4 : ℝ) • a + p) + (a - (2 : ℝ) • p - (1 / 2 : ℝ) • (a - (2 : ℝ) • g)) = g := by
  module

lemma lin_comb_qshear_3 {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) :
    (-1 / 4 : ℝ) • ((4 : ℝ) • a + (2 : ℝ) • b) + ((2 : ℝ) • a + (1 / 2 : ℝ) • b) = a := by
  module

lemma lin_comb_qshear_4 {V : Type*} [AddCommGroup V] [Module ℝ V] (a p y : V) :
    ((4 : ℝ) • a + (2 : ℝ) • p) - (2 : ℝ) • ((2 : ℝ) • a + (p - (1 / 2 : ℝ) • y)) = y := by
  module

lemma lin_comb_qshear_retract {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) :
    (2 : ℝ) • a + (b - (1 / 2 : ℝ) • b) = (2 : ℝ) • a + (1 / 2 : ℝ) • b := by
  module

lemma lin_comb_qshear_u2 {V : Type*} [AddCommGroup V] [Module ℝ V] (c₁ c₂ : ℝ)
    (hc : c₁ * c₂ = 1) (a : V) :
    c₁ • (c₂ • a) = a := by
  rw [smul_smul, hc, one_smul]

/-- **Constant-Coefficient Principal Equivalence for `𝒬_shear(b)`**:
Exact two-sided `ContinuousLinearEquiv` for the uniformized principal symbol of `𝒬_shear(b)`,
independent of `b ∈ (-1, 1)`. -/
def qShearPrincipalEquiv (s : ℕ) :
    ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) ≃L[ℝ]
      ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) := by
  refine ContinuousLinearEquiv.equivOfInverse
    (qShearPrincipalCLM s) (qShearPrincipalInvCLM s) ?_ ?_
  · rintro ⟨⟨u₁, u₂⟩, G⟩
    rw [qShearPrincipalCLM_apply, qShearPrincipalInvCLM_apply]
    have hy3_perp :
        retractEvenL2CLM (s + 2)
          ((oneSubLapL2SqEquiv (s + 2) u₁).1 - (2 : ℝ) • oneSubSphereLapEvenEquiv (s + 2) G) =
        oneSubLapL2SqEquiv (s + 2) u₁ -
          (2 : ℝ) • oneSubSphereLapL2Equiv (s + 2) (retractEvenL2CLM (s + 4) G) := by
      rw [ContinuousLinearMap.map_sub, retractEvenL2CLM_subtype,
          ContinuousLinearMap.map_smul, retractEvenL2CLM_oneSubSphereLapEven]
    have hG_cancel :
        (oneSubLapL2CubeEquiv s).symm (oneSubLapL2SqEquiv s (retractEvenL2CLM (s + 4) G)) =
        (oneSubLapL2SqEquiv (s + 2)).symm
          (oneSubSphereLapL2Equiv (s + 2) (retractEvenL2CLM (s + 4) G)) := by
      apply (oneSubLapL2CubeEquiv s).injective
      rw [(oneSubLapL2CubeEquiv s).apply_symm_apply, oneSubLapL2CubeEquiv_eq_comp_sq,
          (oneSubLapL2SqEquiv (s + 2)).apply_symm_apply]
      rfl
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only
    · rw [hy3_perp, ContinuousLinearEquiv.map_add, ContinuousLinearEquiv.map_smul,
          (oneSubLapL2CubeEquiv s).symm_apply_apply,
          ContinuousLinearEquiv.map_sub, (oneSubLapL2SqEquiv (s + 2)).symm_apply_apply,
          ContinuousLinearEquiv.map_smul, hG_cancel]
      exact lin_comb_qshear_1 u₁ _
    · rw [ContinuousLinearEquiv.map_smul, (oneSubLapL2CubeEquiv s).symm_apply_apply]
      exact lin_comb_qshear_u2 (-4 : ℝ) (-1 / 4 : ℝ) (by norm_num) u₂
    · rw [hy3_perp, ContinuousLinearEquiv.map_add, ContinuousLinearEquiv.map_smul,
          (oneSubLapL2SqEquiv s).symm_apply_apply]
      have hu1_G :
          ((oneSubLapL2SqEquiv s).symm (oneSubLapL2CubeEquiv s u₁)).1 =
          (oneSubSphereLapEvenEquiv (s + 2)).symm ((oneSubLapL2SqEquiv (s + 2) u₁).1) := by
        apply (oneSubSphereLapEvenEquiv (s + 2)).injective
        rw [(oneSubSphereLapEvenEquiv (s + 2)).apply_symm_apply]
        have h1 : oneSubLapL2CubeEquiv s u₁ =
            oneSubLapL2SqEquiv s (oneSubSphereLapL2Equiv (s + 4) u₁) := rfl
        have h2 : oneSubLapL2SqEquiv (s + 2) u₁ =
            oneSubSphereLapL2Equiv (s + 2) (oneSubSphereLapL2Equiv (s + 4) u₁) := rfl
        rw [h1, (oneSubLapL2SqEquiv s).symm_apply_apply, h2,
            coe_oneSubSphereLapL2Equiv_apply (s + 2)]
      have hG_perp_inv :
          (oneSubSphereLapEvenEquiv (s + 2)).symm
            ((oneSubSphereLapL2Equiv (s + 2) (retractEvenL2CLM (s + 4) G)).1) =
          projEvenL2CLM (s + 4) G := by
        apply (oneSubSphereLapEvenEquiv (s + 2)).injective
        rw [(oneSubSphereLapEvenEquiv (s + 2)).apply_symm_apply,
            coe_oneSubSphereLapL2Equiv_apply, coe_retractEvenL2CLM_apply]
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
        ContinuousLinearEquiv.map_sub, ContinuousLinearEquiv.map_smul]
      rw [hu1_G, coe_retractEvenL2CLM_apply, hG_perp_inv,
          (oneSubSphereLapEvenEquiv (s + 2)).symm_apply_apply]
      exact lin_comb_qshear_2 _ (projEvenL2CLM (s + 4) G) G
  · rintro ⟨⟨y₁, y₂⟩, y₃⟩
    rw [qShearPrincipalInvCLM_apply, qShearPrincipalCLM_apply]
    have hG_retract :
        retractEvenL2CLM (s + 4)
          ((2 : ℝ) • ((oneSubLapL2SqEquiv s).symm y₁).1 +
            (oneSubSphereLapEvenEquiv (s + 2)).symm
              ((retractEvenL2CLM (s + 2) y₃).1 - (1 / 2 : ℝ) • y₃)) =
        (2 : ℝ) • (oneSubLapL2SqEquiv s).symm y₁ +
          (1 / 2 : ℝ) • (oneSubSphereLapL2Equiv (s + 2)).symm (retractEvenL2CLM (s + 2) y₃) := by
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, retractEvenL2CLM_subtype,
          retractEvenL2CLM_oneSubSphereLapEven_symm,
          ContinuousLinearMap.map_sub, retractEvenL2CLM_subtype,
          ContinuousLinearMap.map_smul, ContinuousLinearEquiv.map_sub,
          ContinuousLinearEquiv.map_smul]
      exact lin_comb_qshear_retract _ _
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only
    · rw [hG_retract,
          ContinuousLinearEquiv.map_add, ContinuousLinearEquiv.map_add,
          ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul,
          ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul,
          (oneSubLapL2CubeEquiv s).apply_symm_apply,
          (oneSubLapL2SqEquiv s).apply_symm_apply]
      have hy3_cancel :
          oneSubLapL2CubeEquiv s
            ((oneSubLapL2SqEquiv (s + 2)).symm (retractEvenL2CLM (s + 2) y₃)) =
          oneSubSphereLapL2Equiv s (retractEvenL2CLM (s + 2) y₃) := by
        rw [oneSubLapL2CubeEquiv_eq_comp_sq, (oneSubLapL2SqEquiv (s + 2)).apply_symm_apply]
      have hy3_cancel2 :
          oneSubLapL2SqEquiv s
            ((oneSubSphereLapL2Equiv (s + 2)).symm (retractEvenL2CLM (s + 2) y₃)) =
          oneSubSphereLapL2Equiv s (retractEvenL2CLM (s + 2) y₃) := by
        change oneSubSphereLapL2Equiv s
          (oneSubSphereLapL2Equiv (s + 2)
            ((oneSubSphereLapL2Equiv (s + 2)).symm (retractEvenL2CLM (s + 2) y₃))) = _
        rw [(oneSubSphereLapL2Equiv (s + 2)).apply_symm_apply]
      rw [hy3_cancel, hy3_cancel2]
      exact lin_comb_qshear_3 y₁ _
    · rw [ContinuousLinearEquiv.map_smul, (oneSubLapL2CubeEquiv s).apply_symm_apply]
      exact lin_comb_qshear_u2 (-1 / 4 : ℝ) (-4 : ℝ) (by norm_num) y₂
    · rw [ContinuousLinearEquiv.map_add, ContinuousLinearEquiv.map_smul,
          ContinuousLinearEquiv.map_smul, (oneSubLapL2SqEquiv (s + 2)).apply_symm_apply,
          Submodule.coe_add, Submodule.coe_smul_of_tower,
          ContinuousLinearEquiv.map_add, ContinuousLinearEquiv.map_smul,
          (oneSubSphereLapEvenEquiv (s + 2)).apply_symm_apply]
      have hy1_cancel :
          (oneSubLapL2SqEquiv (s + 2) ((oneSubLapL2CubeEquiv s).symm y₁)).1 =
          oneSubSphereLapEvenEquiv (s + 2) (((oneSubLapL2SqEquiv s).symm y₁).1) := by
        rw [oneSubLapL2CubeEquiv_symm_eq_comp_sq, (oneSubLapL2SqEquiv (s + 2)).apply_symm_apply]
        have h : (oneSubLapL2SqEquiv s).symm y₁ =
            (oneSubSphereLapL2Equiv (s + 2)).symm ((oneSubSphereLapL2Equiv s).symm y₁) := rfl
        rw [h, ← coe_oneSubSphereLapL2Equiv_apply,
            (oneSubSphereLapL2Equiv (s + 2)).apply_symm_apply]
      rw [hy1_cancel]
      exact lin_comb_qshear_4 _ (retractEvenL2CLM (s + 2) y₃).1 y₃

/-! ### 2. Global Two-Chart Differential Operator Extension `extendChartDiffOpCLM` -/

/-- Lift a single-chart `C^∞` coefficient `g : Pt2 → ℝ` on `stereoDisk2 4` multiplied by
`psiStereo2` (supported in `{normSq2 ≤ 2}`) in chart `b₀` to a global `SmoothSphereFn`. -/
def mulPsiLift (b₀ : Bool) (g : Pt2 → ℝ)
    (hg : ContDiffOn ℝ smoothOrder g (stereoDisk2 4)) : SmoothSphereFn where
  chart b p :=
    if b = b₀ then
      if normSq2 p < 3 then psiStereo2 p * g p else 0
    else
      if (1 / 3 : ℝ) < normSq2 p then
        psiStereo2 (stereoTransition2 p) * g (stereoTransition2 p)
      else 0
  smooth b := by
    have hcont_norm : Continuous normSq2 := differentiable_normSq2.continuous
    have hopen4 : IsOpen (stereoDisk2 4) := isOpen_lt hcont_norm continuous_const
    rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases hbb : b = b₀
    · simp only [hbb, ↓reduceIte]
      by_cases hp3 : normSq2 p₀ < 3
      · have hopen3 : IsOpen (stereoDisk2 3) := isOpen_lt hcont_norm continuous_const
        have hev :
            (fun p : Pt2 => if normSq2 p < 3 then psiStereo2 p * g p else 0) =ᶠ[𝓝 p₀]
            (fun p : Pt2 => psiStereo2 p * g p) := by
          filter_upwards [hopen3.mem_nhds hp3] with p hp
          have _ : normSq2 p < 3 := hp
          split_ifs
          rfl
        have hg_at : ContDiffAt ℝ smoothOrder g p₀ :=
          hg.contDiffAt (hopen4.mem_nhds (by linarith : normSq2 p₀ < 4))
        exact (contDiff_psiStereo2.contDiffAt.mul hg_at).congr_of_eventuallyEq hev
      · have hgt2 : 2 < normSq2 p₀ := by linarith [not_lt.mp hp3]
        have hopen2 : IsOpen {p : Pt2 | 2 < normSq2 p} := isOpen_lt continuous_const hcont_norm
        have hev :
            (fun p : Pt2 => if normSq2 p < 3 then psiStereo2 p * g p else 0) =ᶠ[𝓝 p₀]
            (fun _ : Pt2 => (0 : ℝ)) := by
          filter_upwards [hopen2.mem_nhds hgt2] with p hp
          split_ifs with hlt
          · rw [psiStereo2_eq_zero_of_ge (le_of_lt hp), zero_mul]
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
    · simp only [hbb, ↓reduceIte]
      by_cases hp_in : normSq2 p₀ < 1 / 2
      · have hopen_half : IsOpen (stereoDisk2 (1 / 2)) := isOpen_lt hcont_norm continuous_const
        have hev :
            (fun p : Pt2 =>
              if (1 / 3 : ℝ) < normSq2 p then
                psiStereo2 (stereoTransition2 p) * g (stereoTransition2 p)
              else 0) =ᶠ[𝓝 p₀]
            (fun _ : Pt2 => (0 : ℝ)) := by
          filter_upwards [hopen_half.mem_nhds hp_in] with p hp
          split_ifs with hgt
          · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
            have hτ_ge2 : 2 ≤ normSq2 (stereoTransition2 p) := by
              rw [normSq2_stereoTransition2 hne, le_div_iff₀ (by linarith : 0 < normSq2 p)]
              have : normSq2 p < 1 / 2 := hp
              linarith
            rw [psiStereo2_eq_zero_of_ge hτ_ge2, zero_mul]
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hgt13 : (1 / 3 : ℝ) < normSq2 p₀ := by linarith [not_lt.mp hp_in]
        have hopen13 : IsOpen {p : Pt2 | (1 / 3 : ℝ) < normSq2 p} :=
          isOpen_lt continuous_const hcont_norm
        have hev :
            (fun p : Pt2 =>
              if (1 / 3 : ℝ) < normSq2 p then
                psiStereo2 (stereoTransition2 p) * g (stereoTransition2 p)
              else 0) =ᶠ[𝓝 p₀]
            (fun p : Pt2 => psiStereo2 (stereoTransition2 p) * g (stereoTransition2 p)) := by
          filter_upwards [hopen13.mem_nhds hgt13] with p hp
          have _ : (1 / 3 : ℝ) < normSq2 p := hp
          split_ifs
          rfl
        have hne₀ : normSq2 p₀ ≠ 0 := ne_of_gt (by linarith)
        have hτ_mem : stereoTransition2 p₀ ∈ stereoDisk2 4 := by
          change normSq2 (stereoTransition2 p₀) < 4
          rw [normSq2_stereoTransition2 hne₀, div_lt_iff₀ (by linarith : 0 < normSq2 p₀)]
          linarith
        have hτ_at : ContDiffAt ℝ smoothOrder stereoTransition2 p₀ :=
          (contDiffOn_stereoTransition2 (s := {p : Pt2 | (1 / 3 : ℝ) < normSq2 p})
            (fun q hq => ne_of_gt (by linarith [show (1 / 3 : ℝ) < normSq2 q from hq]))).contDiffAt
            (hopen13.mem_nhds hgt13)
        have hg_opp : ContDiffAt ℝ smoothOrder (fun p => g (stereoTransition2 p)) p₀ :=
          (hg.contDiffAt (hopen4.mem_nhds hτ_mem)).comp p₀ hτ_at
        have hpsi_opp : ContDiffAt ℝ smoothOrder (fun p => psiStereo2 (stereoTransition2 p)) p₀ :=
          contDiff_psiStereo2.contDiffAt.comp p₀ hτ_at
        exact (hpsi_opp.mul hg_opp).congr_of_eventuallyEq hev
  transition p hp := by
    have hpos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
    have hiff1 : ((1 / 3 : ℝ) < normSq2 (stereoTransition2 p)) ↔ normSq2 p < 3 := by
      rw [normSq2_stereoTransition2 hp, lt_div_iff₀ hpos]
      constructor <;> intro h <;> linarith
    have hiff2 : (normSq2 (stereoTransition2 p) < 3) ↔ (1 / 3 : ℝ) < normSq2 p := by
      rw [normSq2_stereoTransition2 hp, div_lt_iff₀ hpos]
      constructor <;> intro h <;> linarith
    cases b₀ <;> dsimp
    · split_ifs with hτ3 h13 h13
      · rfl
      · exact False.elim (h13 (hiff2.mp hτ3))
      · exact False.elim (hτ3 (hiff2.mpr h13))
      · rfl
    · split_ifs with hτ13 h3 h3
      · rw [stereoTransition2_involutive hp]
      · exact False.elim (h3 (hiff1.mp hτ13))
      · exact False.elim (hτ13 (hiff1.mpr h3))
      · rfl

lemma mulPsiLift_chart_same (b₀ : Bool) (g : Pt2 → ℝ)
    (hg : ContDiffOn ℝ smoothOrder g (stereoDisk2 4)) (p : Pt2) :
    (mulPsiLift b₀ g hg).chart b₀ p = psiStereo2 p * g p := by
  dsimp [mulPsiLift]
  simp only [↓reduceIte]
  split_ifs with h3
  · rfl
  · rw [psiStereo2_eq_zero_of_ge (by linarith [not_lt.mp h3]), zero_mul]

lemma mulPsiLift_chart_opp (b₀ : Bool) (g : Pt2 → ℝ)
    (hg : ContDiffOn ℝ smoothOrder g (stereoDisk2 4)) (p : Pt2) :
    (mulPsiLift b₀ g hg).chart (!b₀) p =
      if (1 / 3 : ℝ) < normSq2 p then
        psiStereo2 (stereoTransition2 p) * g (stereoTransition2 p)
      else 0 := by
  cases b₀ <;> rfl

lemma SmoothSphereFn.sum_chart {ι : Type} (S : Finset ι) (F : ι → SmoothSphereFn)
    (b₀ : Bool) (p : Pt2) :
    (∑ x ∈ S, F x).chart b₀ p = ∑ x ∈ S, (F x).chart b₀ p := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

/-- Iterated `SO(3)` Killing word `killWordL α` extended to `SphereH (s + α.length) →L[ℝ] SphereH s`. -/
def killWordLH : (α : List (Fin 3)) → (s : ℕ) → SphereH (s + α.length) →L[ℝ] SphereH s
  | [], s => ContinuousLinearMap.id ℝ (SphereH s)
  | j :: α, s =>
    have heq : s + (j :: α).length = (s + 1) + α.length := by simp; omega
    (killLH j s).comp ((killWordLH α (s + 1)).comp (sphereIncl _ _ (le_of_eq heq.symm)))

@[simp] lemma killWordLH_smooth (α : List (Fin 3)) (s : ℕ) (f : SmoothSphereFn) :
    killWordLH α s (smoothToSphereH (s + α.length) f) =
      smoothToSphereH s (killWordL α f) := by
  induction α generalizing s with
  | nil => simp [killWordLH, killWordL]
  | cons j α ih =>
    dsimp [killWordLH, killWordL]
    rw [sphereIncl_smooth, ih (s + 1), killLH_smooth]

/-- Any Killing-word operator `a * killWordLH α` of order `α.length < d` is compact as an operator
`SphereH (s + d) →L[ℝ] SphereH s`. -/
lemma isCompactOperator_mulSmooth_killWordLH_lt (a : SmoothSphereFn)
    (α : List (Fin 3)) {s d : ℕ} (hα : α.length < d) :
    IsCompactOperator
      ((mulSmoothCLM a s).comp
        ((killWordLH α s).comp (sphereIncl (s + d) (s + α.length) (by omega)))) := by
  have hlt : s + α.length < s + d := by omega
  exact ((isCompactOperator_sphereIncl hlt).clm_comp (killWordLH α s)).clm_comp (mulSmoothCLM a s)

/-- Global continuous linear extension `SphereH (s + d) →L[ℝ] SphereH s` of a two-chart
differential operator of order `≤ d` specified on `stereoDisk2 4` by coefficients
`c : Bool → Fin n → Pt2 → ℝ` and planar derivative multi-indices `dirs : Fin n → List Bool`
(`(dirs i).length ≤ d`). -/
def extendChartDiffOpCLM (d n : ℕ) (s : ℕ)
    (c : Bool → Fin n → Pt2 → ℝ)
    (hc : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool)
    (hdirs : ∀ i : Fin n, (dirs i).length ≤ d) :
    SphereH (s + d) →L[ℝ] SphereH s :=
  ∑ b : Bool, ∑ i : Fin n,
    let m := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose
    let κ := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose
    let α := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose
    have hspec :=
      (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
    ∑ k : Fin m,
      have hlen : (α k).length ≤ d := (hspec.2.1 k).trans (hdirs i)
      let coeff_fn : SmoothSphereFn :=
        mulPsiLift b (fun p => c b i p * κ k p)
          ((hc b i).mul (hspec.1 k).contDiffOn)
      (mulSmoothCLM coeff_fn s).comp
        ((killWordLH (α k) s).comp (sphereIncl (s + d) (s + (α k).length) (by omega)))

/-- Action of `extendChartDiffOpCLM` on `smoothToSphereH (s + d) f`: whenever the two-chart
differential expression `p ↦ ∑ i, c b i p * iterPDeriv (dirs i) (f.chart b) p` is transition-
compatible across `{1/4 < normSq2 p < 4}`, `extendChartDiffOpCLM` agrees on `SmoothSphereFn` with
`SmoothSphereFn.ofDiskSmooth` (and evaluates to that exact differential expression on `stereoDisk2 4`). -/
lemma extendChartDiffOpCLM_smooth_eq_ofDiskSmooth (d n : ℕ) (s : ℕ)
    (c : Bool → Fin n → Pt2 → ℝ)
    (hc : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool)
    (hdirs : ∀ i : Fin n, (dirs i).length ≤ d)
    (f : SmoothSphereFn)
    (htrans : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      (∑ i : Fin n, c false i (stereoTransition2 p) *
        iterPDeriv (dirs i) (f.chart false) (stereoTransition2 p)) =
      (∑ i : Fin n, c true i p * iterPDeriv (dirs i) (f.chart true) p)) :
    let Df : Bool → Pt2 → ℝ := fun b p =>
      ∑ i : Fin n, c b i p * iterPDeriv (dirs i) (f.chart b) p
    have hDf_sm : ∀ b : Bool, ContDiffOn ℝ smoothOrder (Df b) (stereoDisk2 4) := fun b =>
      ContDiffOn.sum fun i _ =>
        (hc b i).mul (contDiff_smooth_iterPDeriv (dirs i) (f.smooth b)).contDiffOn
    extendChartDiffOpCLM d n s c hc dirs hdirs (smoothToSphereH (s + d) f) =
      smoothToSphereH s (SmoothSphereFn.ofDiskSmooth Df hDf_sm htrans) := by
  intro Df hDf_sm
  let termFn : Bool → Fin n → SmoothSphereFn := fun b i =>
    let m := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose
    let κ := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose
    let α := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose
    have hspec :=
      (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
    ∑ k : Fin m,
      mulPsiLift b (fun p => c b i p * κ k p) ((hc b i).mul (hspec.1 k).contDiffOn) *
        killWordL (α k) f
  let sumFn : SmoothSphereFn := ∑ b : Bool, ∑ i : Fin n, termFn b i
  have hmap : extendChartDiffOpCLM d n s c hc dirs hdirs (smoothToSphereH (s + d) f) =
      smoothToSphereH s sumFn := by
    unfold extendChartDiffOpCLM
    change _ = smoothToSphereHLM s (∑ b : Bool, ∑ i : Fin n, termFn b i)
    rw [_root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [_root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [termFn]
    rw [_root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hmap]
  congr 1
  have hchart_sum : ∀ (b₀ b : Bool) (p : Pt2),
      (∑ i : Fin n, (termFn b i).chart b₀ p) =
      if b₀ = b then
        (if normSq2 p < 3 then psiStereo2 p * Df b p else 0)
      else
        (if (1 / 3 : ℝ) < normSq2 p then
          psiStereo2 (stereoTransition2 p) * Df b (stereoTransition2 p)
        else 0) := by
    intro b₀ b p
    by_cases hbb : b₀ = b
    · subst hbb
      simp only [↓reduceIte]
      by_cases hp3 : normSq2 p < 3
      · simp only [hp3, ↓reduceIte]
        dsimp [Df]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [termFn]
        rw [SmoothSphereFn.sum_chart]
        have hspec :=
          (exists_iterPDeriv_chart_killing_decomp b₀ (dirs i)).choose_spec.choose_spec.choose_spec
        rw [hspec.2.2 f p, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [SmoothSphereFn.mul_chart, mulPsiLift_chart_same b₀ _ _ p]
        ring
      · simp only [hp3, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [termFn]
        rw [SmoothSphereFn.sum_chart]
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp [mulPsiLift]
        simp [hp3]
    · simp only [hbb, ↓reduceIte]
      have hb0_opp : b₀ = !b := by cases b₀ <;> cases b <;> simp_all
      by_cases h13 : (1 / 3 : ℝ) < normSq2 p
      · simp only [h13, ↓reduceIte]
        have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
        dsimp [Df]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [termFn]
        rw [SmoothSphereFn.sum_chart]
        let α := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose
        have hspec :=
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
        rw [hspec.2.2 f (stereoTransition2 p), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        subst hb0_opp
        simp only [SmoothSphereFn.mul_chart, mulPsiLift_chart_opp b _ _ p, h13, ↓reduceIte]
        have htr := (killWordL (α k) f).transition_bool (!b) hne
        simp only [Bool.not_not] at htr
        rw [htr]
        ring
      · simp only [h13, ↓reduceIte]
        subst hb0_opp
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [termFn]
        rw [SmoothSphereFn.sum_chart]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [SmoothSphereFn.mul_chart, mulPsiLift_chart_opp b _ _ p, h13, ↓reduceIte,
          zero_mul]
  have hsum_chart : ∀ (b₀ : Bool) (p : Pt2),
      sumFn.chart b₀ p =
        (if normSq2 p < 3 then psiStereo2 p * Df b₀ p else 0) +
        (if (1 / 3 : ℝ) < normSq2 p then
          psiStereo2 (stereoTransition2 p) * Df (!b₀) (stereoTransition2 p)
        else 0) := by
    intro b₀ p
    dsimp only [sumFn]
    rw [SmoothSphereFn.sum_chart, Fintype.sum_bool,
        SmoothSphereFn.sum_chart, SmoothSphereFn.sum_chart,
        hchart_sum b₀ true p, hchart_sum b₀ false p]
    cases b₀ <;> simp [add_comm]
  have h_on_disk4 : ∀ (b₀ : Bool) {p : Pt2}, normSq2 p < 4 →
      sumFn.chart b₀ p = Df b₀ p := by
    intro b₀ p hp4
    rw [hsum_chart b₀ p]
    have h1 : (if normSq2 p < 3 then psiStereo2 p * Df b₀ p else 0) = psiStereo2 p * Df b₀ p := by
      split_ifs with h3
      · rfl
      · rw [psiStereo2_eq_zero_of_ge (by linarith [not_lt.mp h3]), zero_mul]
    rw [h1]
    by_cases hlow : normSq2 p ≤ 1 / 2
    · rw [psiStereo2_eq_one_of_le hlow, one_mul]
      split_ifs with h13
      · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
        have hge2 : 2 ≤ normSq2 (stereoTransition2 p) := by
          rw [normSq2_stereoTransition2 hne, le_div_iff₀ (by linarith : 0 < normSq2 p)]
          linarith
        rw [psiStereo2_eq_zero_of_ge hge2, zero_mul, add_zero]
      · exact add_zero _
    · have hgt : (1 / 2 : ℝ) < normSq2 p := not_le.mp hlow
      have h13 : (1 / 3 : ℝ) < normSq2 p := by linarith
      have h14 : (1 / 4 : ℝ) < normSq2 p := by linarith
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
      simp only [h13, ↓reduceIte]
      have htr_Df : Df (!b₀) (stereoTransition2 p) = Df b₀ p := by
        cases b₀
        · have hτ_gt : (1 / 4 : ℝ) < normSq2 (stereoTransition2 p) := by
            rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith : 0 < normSq2 p)]; linarith
          have hτ_lt : normSq2 (stereoTransition2 p) < 4 := by
            rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith : 0 < normSq2 p)]; linarith
          have h := htrans (stereoTransition2 p) hτ_gt hτ_lt
          rw [stereoTransition2_involutive hne] at h
          exact h.symm
        · exact htrans p h14 hp4
      rw [htr_Df]
      have hpart := psiStereo2_partition hne
      linear_combination (Df b₀ p) * hpart
  ext b₀ p
  by_cases hp4 : normSq2 p < 4
  · rw [h_on_disk4 b₀ hp4, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 Df hDf_sm htrans b₀ hp4]
  · have hge4 : 4 ≤ normSq2 p := not_lt.mp hp4
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
      rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith : 0 < normSq2 p)]; linarith
    rw [← sumFn.transition_bool b₀ hne,
        ← (SmoothSphereFn.ofDiskSmooth Df hDf_sm htrans).transition_bool b₀ hne,
        h_on_disk4 (!b₀) hτ4,
        SmoothSphereFn.ofDiskSmooth_eq_on_disk4 Df hDf_sm htrans (!b₀) hτ4]

lemma isCompactOperator_clm_sum {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Finset ι) (T : ι → E →L[ℝ] F)
    (hT : ∀ i ∈ S, IsCompactOperator (T i)) :
    IsCompactOperator (⇑(∑ i ∈ S, T i) : E → F) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hcoe : (⇑(T a + ∑ i ∈ S, T i) : E → F) = ⇑(T a) + ⇑(∑ i ∈ S, T i) := rfl
    rw [hcoe]
    exact (hT a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hT i (Finset.mem_insert_of_mem hi))

/-- Any `extendChartDiffOpCLM` of strictly lower order (`(dirs i).length < d` for all `i`) is a
compact operator `SphereH (s + d) →L[ℝ] SphereH s`. -/
lemma isCompactOperator_extendChartDiffOpCLM_lt (d n : ℕ) (s : ℕ)
    (c : Bool → Fin n → Pt2 → ℝ)
    (hc : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool)
    (hdirs_lt : ∀ i : Fin n, (dirs i).length < d) :
    IsCompactOperator
      (extendChartDiffOpCLM d n s c hc dirs (fun i => le_of_lt (hdirs_lt i))) := by
  unfold extendChartDiffOpCLM
  refine isCompactOperator_clm_sum Finset.univ _ fun b _ =>
    isCompactOperator_clm_sum Finset.univ _ fun i _ =>
      isCompactOperator_clm_sum Finset.univ _ fun k _ => ?_
  have hspec :=
    (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
  exact isCompactOperator_mulSmooth_killWordLH_lt _ _
    (lt_of_le_of_lt (hspec.2.1 k) (hdirs_lt i))

/-! ### 3. Stereographic Hodge Calculus, `sphereLapMeanZeroEquiv`, `biharmonicSpin2L2Equiv`, and `preNeckTorsionEquiv` -/

lemma convex_openBox2 : Convex ℝ openBox2 :=
  (convex_Ioo (-2 : ℝ) 2).prod (convex_Ioo (-2 : ℝ) 2)

lemma zero_mem_openBox2 : ((0 : ℝ), (0 : ℝ)) ∈ openBox2 :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

lemma eq_at_origin_on_openBox2_of_pderiv_zero {f : Pt2 → ℝ}
    (hf : ∀ p ∈ openBox2, DifferentiableAt ℝ f p)
    (hX : ∀ p ∈ openBox2, pderivX f p = 0)
    (hY : ∀ p ∈ openBox2, pderivY f p = 0) :
    ∀ p ∈ openBox2, f p = f (0, 0) := by
  have hdiffOn : DifferentiableOn ℝ f openBox2 :=
    fun q hq => (hf q hq).differentiableWithinAt
  have hfd0 : ∀ q ∈ openBox2, fderivWithin ℝ f openBox2 q = 0 := by
    intro q hq
    rw [fderivWithin_of_isOpen isOpen_openBox2 hq]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_pt2_apply, hX q hq, hY q hq]
    simp
  intro p hp
  exact convex_openBox2.is_const_of_fderivWithin_eq_zero hdiffOn hfd0 hp zero_mem_openBox2

lemma sum_killVec_mul_killChart (g : Pt2 → ℝ) (b : Bool) (p : Pt2) :
    (∑ j : Fin 3, killVecX b j p * killChart b j g p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivX g p) ∧
    (∑ j : Fin 3, killVecY b j p * killChart b j g p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivY g p) := by
  cases b <;>
    (simp only [Fin.sum_univ_three]
     dsimp [killChart, killVecX, killVecY, poleSign, normSq2]
     constructor <;> ring)

lemma sphereLapH_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (sphereLapH r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (sphereLapH s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma oneSubSphereLapCLM_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (oneSubSphereLapCLM r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (oneSubSphereLapCLM s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma evalChartH_sphereIncl {s r : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (u : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH r hr (sphereIncl s r hrs u) b p = evalChartH s (hr.trans hrs) u b p := by
  have hs : ([] : List Bool).length + 2 ≤ s := by simp; omega
  by_cases hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  · rw [evalChartH_eq_box r hr _ b hp, evalChartH_eq_box s (hr.trans hrs) u b hp]
    refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (evalIterPDerivCLM r [] hr b p hp).comp (sphereIncl s r hrs))
      (L₂ := evalIterPDerivCLM s [] hs b p hp) fun f => ?_)) u
    simp
  · have hp_gt4 : 4 < normSq2 p := by
      by_contra hle
      exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    have htr_mem : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
      apply mem_box2_of_normSq2_le_four
      rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
    unfold evalChartH
    simp only [hp, ↓reduceDIte]
    refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (evalIterPDerivCLM r [] hr (!b) (stereoTransition2 p) htr_mem).comp (sphereIncl s r hrs))
      (L₂ := evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_mem) fun f => ?_)) u
    simp

lemma inner_sphereLapH_zero_self (u : SphereH 2) :
    inner ℝ (sphereLapH 0 u) (sphereIncl 2 0 (by omega) u) =
      -∑ j : Fin 3, ‖killLH j 0 (sphereIncl 2 1 (by omega) u)‖ ^ 2 := by
  let Φ₁ : SphereH 2 → ℝ := fun w => inner ℝ (sphereLapH 0 w) (sphereIncl 2 0 (by omega) w)
  let Φ₂ : SphereH 2 → ℝ := fun w =>
    -∑ j : Fin 3, ‖killLH j 0 (sphereIncl 2 1 (by omega) w)‖ ^ 2
  refine congrFun (eq_of_smoothToSphereH_eq
    ((sphereLapH 0).continuous.inner (sphereIncl 2 0 _).continuous)
    ((continuous_finsetSum _ fun j _ =>
      (continuous_norm.comp ((killLH j 0).comp (sphereIncl 2 1 _)).continuous).pow 2).neg)
    fun f => ?_) u
  dsimp [Φ₁, Φ₂]
  simp only [sphereLapH_smooth, sphereIncl_smooth, killLH_smooth, inner_smoothToSphereH,
    norm_sq_smoothToSphereH, sphereSobolevInner, sphereLap_apply]
  trans ∑ j : Fin 3, sphereIntegral (killL j (killL j f) * f)
  · change sphereIntegralLM ((∑ j : Fin 3, killL j (killL j f)) * f) = _
    have hmul : (∑ j : Fin 3, killL j (killL j f)) * f =
        ∑ j : Fin 3, (killL j (killL j f) * f) := Finset.sum_mul _ _ _
    rw [hmul, map_sum]; rfl
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => sphereIntegral_killL_mul j (killL j f) f

/-- Restricted Laplacian `Δ_γ : SphereEvenMeanZeroH (s + 2) →L[ℝ] SphereEvenMeanZeroH s`. -/
def sphereLapMeanZeroCLM (s : ℕ) :
    SphereEvenMeanZeroH (s + 2) →L[ℝ] SphereEvenMeanZeroH s :=
  (((sphereLapEvenH s).comp (SphereEvenMeanZeroSubmodule (s + 2)).subtypeL)).codRestrict
    (SphereEvenMeanZeroSubmodule s) fun u => by
      rw [mem_sphereEvenMeanZeroSubmodule_iff]
      exact l2PairOneCLM_sphereLapH s u.1.1

lemma ker_sphereLapMeanZeroCLM (s : ℕ) (u : SphereEvenMeanZeroH (s + 2))
    (hu : sphereLapMeanZeroCLM s u = 0) : u = 0 := by
  have hlap_s : sphereLapH s u.1.1 = 0 := by
    have h1 := congrArg (fun x : SphereEvenMeanZeroH s => x.1.1) hu
    simpa [sphereLapMeanZeroCLM] using h1
  let v2 : SphereH 2 := sphereIncl (s + 2) 2 (by omega) u.1.1
  have hlap_2 : sphereLapH 0 v2 = 0 := by
    have hc := congrFun (congrArg DFunLike.coe (sphereLapH_comp_incl s 0 (Nat.zero_le s))) u.1.1
    dsimp [v2] at hc ⊢
    rw [hc, hlap_s, map_zero]
  let v4 : SphereH 4 := (oneSubSphereLapEquiv 2).symm v2
  have hv4_incl : sphereIncl 4 2 (by omega) v4 = v2 := by
    apply (oneSubSphereLapEquiv 0).injective
    simp only [oneSubSphereLapEquiv_apply]
    have hc := congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl 2 0 (by omega))) v4
    dsimp at hc
    rw [hc, ← oneSubSphereLapEquiv_apply 2 v4, (oneSubSphereLapEquiv 2).apply_symm_apply]
    simp [oneSubSphereLapCLM, hlap_2]
  let v3 : SphereH 3 := sphereIncl 4 3 (by omega) v4
  have hv3_to_2 : sphereIncl 3 2 (by omega) v3 = v2 := by
    dsimp [v3]
    rw [← ContinuousLinearMap.comp_apply, sphereIncl_comp, hv4_incl]
  have hv3_to_1 : sphereIncl 3 1 (by omega) v3 = sphereIncl 2 1 (by omega) v2 := by
    rw [← hv3_to_2, ← ContinuousLinearMap.comp_apply (sphereIncl 2 1 _) (sphereIncl 3 2 _),
        sphereIncl_comp]
  have hkill_zero : ∀ j : Fin 3, killLH j 2 v3 = 0 := by
    have hen := inner_sphereLapH_zero_self v2
    rw [hlap_2, inner_zero_left] at hen
    have hsum0 : ∑ j : Fin 3, ‖killLH j 0 (sphereIncl 2 1 (by omega) v2)‖ ^ 2 = 0 := by
      linarith
    intro j
    have hj_sq : ‖killLH j 0 (sphereIncl 2 1 (by omega) v2)‖ ^ 2 = 0 :=
      le_antisymm
        (by
          rw [← hsum0]
          exact Finset.single_le_sum
            (f := fun i : Fin 3 => ‖killLH i 0 (sphereIncl 2 1 (by omega) v2)‖ ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j))
        (sq_nonneg _)
    have hj0 : killLH j 0 (sphereIncl 2 1 (by omega) v2) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hj_sq)
    apply sphereIncl_injective 2 0 (by omega)
    rw [map_zero]
    have hcomm := congrFun (congrArg DFunLike.coe (killLH_comp_sphereIncl j 2 0 (by omega))) v3
    dsimp at hcomm
    rw [← hcomm, hv3_to_1, hj0]
  let F : Bool → Pt2 → ℝ := evalChartH 3 (by omega) v3
  have hF_cd : ∀ b : Bool, ContDiffOn ℝ (1 : WithTop ℕ∞) (F b) openBox2 :=
    fun b => contDiffOn_evalChartH_openBox2 (k := 1) (s := 3) (by omega) v3 b
  have hF_diff : ∀ (b : Bool), ∀ p ∈ openBox2, DifferentiableAt ℝ (F b) p := fun b p hp =>
    ((hF_cd b).contDiffAt (isOpen_openBox2.mem_nhds hp)).differentiableAt one_ne_zero
  have hF_const : ∀ (b : Bool), ∀ p ∈ openBox2, F b p = F b (0, 0) := by
    intro b
    refine eq_at_origin_on_openBox2_of_pderiv_zero (hF_diff b) (fun p hp => ?_) (fun p hp => ?_)
    · have hk : ∀ j : Fin 3, killChart b j (F b) p = 0 := fun j => by
        rw [← evalChartH_killLH_eq_killChart (by omega : 2 ≤ 2) j v3 b hp, hkill_zero j]
        have h0 : (0 : SphereH 2) = smoothToSphereH 2 0 := (smoothToSphereH_zero 2).symm
        rw [h0, evalChartH_smooth]; rfl
      have hsum := (sum_killVec_mul_killChart (F b) b p).1
      simp only [hk, mul_zero, Finset.sum_const_zero] at hsum
      have hpos : 0 < (1 + normSq2 p) ^ 2 / 4 := by
        have h1 := one_add_normSq2_pos p; positivity
      nlinarith
    · have hk : ∀ j : Fin 3, killChart b j (F b) p = 0 := fun j => by
        rw [← evalChartH_killLH_eq_killChart (by omega : 2 ≤ 2) j v3 b hp, hkill_zero j]
        have h0 : (0 : SphereH 2) = smoothToSphereH 2 0 := (smoothToSphereH_zero 2).symm
        rw [h0, evalChartH_smooth]; rfl
      have hsum := (sum_killVec_mul_killChart (F b) b p).2
      simp only [hk, mul_zero, Finset.sum_const_zero] at hsum
      have hpos : 0 < (1 + normSq2 p) ^ 2 / 4 := by
        have h1 := one_add_normSq2_pos p; positivity
      nlinarith
  let c : ℝ := F true (0, 0)
  have hfalse_c : F false (0, 0) = c := by
    have hp10_box : ((1 : ℝ), (0 : ℝ)) ∈ openBox2 :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have htr10 : stereoTransition2 (1, 0) = (1, 0) := by
      ext <;> simp [stereoTransition2, normSq2]
    have hnorm10 : normSq2 (1, 0) = 1 := by simp [normSq2]
    have htr := evalChartH_transition 3 (by omega) v3 (p := (1, 0))
      (by rw [hnorm10]; norm_num) (by rw [hnorm10]; norm_num)
    rw [htr10] at htr
    calc F false (0, 0) = F false (1, 0) := (hF_const false (1, 0) hp10_box).symm
      _ = F true (1, 0) := htr
      _ = c := hF_const true (1, 0) hp10_box
  have hv3_eq : v3 = c • smoothToSphereH 3 1 := by
    apply sub_eq_zero.mp
    refine eq_zero_of_evalChartH_eq_zero (by omega : 2 ≤ 3) fun b p hp2 => ?_
    have hp_open : p ∈ openBox2 := stereoDisk2_four_subset_openBox2 (by change normSq2 p < 4; linarith)
    have hp_box : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := openBox2_subset_box2 hp_open
    rw [evalChartH_eq_box 3 (by omega) _ b hp_box, map_sub, map_smul,
        ← evalChartH_eq_box 3 (by omega) v3 b hp_box,
        ← evalChartH_eq_box 3 (by omega) (smoothToSphereH 3 1) b hp_box,
        evalChartH_smooth]
    change F b p - c * 1 = 0
    rw [mul_one, hF_const b p hp_open]
    cases b
    · rw [hfalse_c, sub_self]
    · exact sub_self c
  have hv2_eq : v2 = c • smoothToSphereH 2 1 := by
    rw [← hv3_to_2, hv3_eq, map_smul, sphereIncl_smooth]
  have hc0 : c = 0 := by
    have hpair : l2PairOneCLM 2 v2 = 0 := by
      dsimp [v2]
      have hi := congrFun (congrArg DFunLike.coe
        (l2PairOneCLM_comp_incl (s + 2) 2 (by omega))) u.1.1
      dsimp at hi
      rw [hi]; exact u.2
    rw [hv2_eq, map_smul, l2PairOneCLM_smooth, smul_eq_mul] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right (ne_of_gt sphereIntegral_one_pos)
  rw [hc0, zero_smul] at hv2_eq
  exact Subtype.ext (Subtype.ext (sphereIncl_injective (s + 2) 2 (by omega)
    (by simpa [v2] using hv2_eq)))

/-- **Round-Sphere Laplacian Isomorphism on `SphereEvenMeanZeroH`**:
`Δ_γ : SphereEvenMeanZeroH (s + 2) ≃L[ℝ] SphereEvenMeanZeroH s` is a topological linear isomorphism
for every `s ∈ ℕ`. -/
def sphereLapMeanZeroEquiv (s : ℕ) :
    SphereEvenMeanZeroH (s + 2) ≃L[ℝ] SphereEvenMeanZeroH s :=
  let negLap : SphereEvenMeanZeroH (s + 2) →L[ℝ] SphereEvenMeanZeroH s :=
    -sphereLapMeanZeroCLM s
  have hdecomp : negLap = (oneSubSphereLapMeanZeroEquiv s).toContinuousLinearMap +
      (-sphereEvenMeanZeroIncl (s + 2) s (by omega)) := by
    ext u
    change -(sphereLapH s u.1.1) = oneSubSphereLapCLM s u.1.1 + -(sphereIncl (s + 2) s _ u.1.1)
    simp [oneSubSphereLapCLM]
    abel
  have hneg_equiv : SphereEvenMeanZeroH (s + 2) ≃L[ℝ] SphereEvenMeanZeroH s :=
    continuousLinearEquivOfCompactPerturbation (oneSubSphereLapMeanZeroEquiv s) hdecomp
      (isCompactOperator_sphereEvenMeanZeroIncl (by omega : s < s + 2)).neg
      (fun u hu => ker_sphereLapMeanZeroCLM s u (neg_eq_zero.mp hu))
  smulContinuousLinearEquiv (-1 : ℝ) (by norm_num) hneg_equiv

@[simp] lemma sphereLapMeanZeroEquiv_apply (s : ℕ) (u : SphereEvenMeanZeroH (s + 2)) :
    sphereLapMeanZeroEquiv s u = sphereLapMeanZeroCLM s u := by
  ext
  change (-1 : ℝ) • (-(sphereLapH s u.1.1)) = sphereLapH s u.1.1
  simp

/-! #### Spin-2 Tracefree Hessian, `biharmonicSpin2L2Equiv`, and `preNeckTorsionEquiv` -/

/-- Three-dimensional Levi-Civita symbol `ε_{a b c} ∈ {-1, 0, 1}` on `Fin 3`. -/
def leviCivita3 (a b c : Fin 3) : ℝ :=
  (((a.val : ℝ) - (b.val : ℝ)) * ((b.val : ℝ) - (c.val : ℝ)) * ((c.val : ℝ) - (a.val : ℝ))) / 2

/-- Ambient `SO(3)` tangential gradient `D_a f = ∑_{b, c} ε_{a b c} ω_b L_c f` on `SmoothSphereFn`. -/
def tangentialGradL (a : Fin 3) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn :=
  ∑ b : Fin 3, ∑ c : Fin 3,
    leviCivita3 a b c • ((LinearMap.mulLeft ℝ (SmoothSphereFn.sphereOmega b)).comp (killL c))

/-- Ambient `SO(3)` tangential gradient `D_a : SphereH (s + 1) →L[ℝ] SphereH s`. -/
def tangentialGradLH (a : Fin 3) (s : ℕ) : SphereH (s + 1) →L[ℝ] SphereH s :=
  ∑ b : Fin 3, ∑ c : Fin 3,
    leviCivita3 a b c • ((mulSmoothCLM (SmoothSphereFn.sphereOmega b) s).comp (killLH c s))

@[simp] lemma tangentialGradLH_smooth (a : Fin 3) (s : ℕ) (f : SmoothSphereFn) :
    tangentialGradLH a s (smoothToSphereH (s + 1) f) =
      smoothToSphereH s (tangentialGradL a f) := by
  unfold tangentialGradLH tangentialGradL
  change _ = smoothToSphereHLM s _
  rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [smoothToSphereH_smul]

/-- Global `SO(3)` tracefree Hessian component `S_{a b}(f) = W_f(L_a, L_b)` on `SmoothSphereFn`. -/
def tracefreeHessL (a b : Fin 3) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn :=
  (1 / 2 : ℝ) • ((killL a).comp (killL b) + (killL b).comp (killL a)) -
    (1 / 2 : ℝ) •
      ((LinearMap.mulLeft ℝ
        ((if a = b then (1 : SmoothSphereFn) else 0) -
          SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega b)).comp sphereLap) +
    (1 / 2 : ℝ) •
      ((LinearMap.mulLeft ℝ (SmoothSphereFn.sphereOmega a)).comp (tangentialGradL b) +
       (LinearMap.mulLeft ℝ (SmoothSphereFn.sphereOmega b)).comp (tangentialGradL a))

/-- Global `SO(3)` tracefree Hessian component `S_{a b} : SphereH (s + 2) →L[ℝ] SphereH s`. -/
def tracefreeHessLH (a b : Fin 3) (s : ℕ) : SphereH (s + 2) →L[ℝ] SphereH s :=
  (1 / 2 : ℝ) • ((killLH a s).comp (killLH b (s + 1)) + (killLH b s).comp (killLH a (s + 1))) -
    (1 / 2 : ℝ) •
      ((mulSmoothCLM
        ((if a = b then (1 : SmoothSphereFn) else 0) -
          SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega b) s).comp (sphereLapH s)) +
    (1 / 2 : ℝ) •
      ((mulSmoothCLM (SmoothSphereFn.sphereOmega a) s).comp
        ((tangentialGradLH b s).comp (sphereIncl (s + 2) (s + 1) (by omega))) +
       (mulSmoothCLM (SmoothSphereFn.sphereOmega b) s).comp
        ((tangentialGradLH a s).comp (sphereIncl (s + 2) (s + 1) (by omega))))

@[simp] lemma tracefreeHessLH_smooth (a b : Fin 3) (s : ℕ) (f : SmoothSphereFn) :
    tracefreeHessLH a b s (smoothToSphereH (s + 2) f) =
      smoothToSphereH s (tracefreeHessL a b f) := by
  simp only [tracefreeHessLH, tracefreeHessL, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, sphereIncl_smooth, sphereLapH_smooth,
    tangentialGradLH_smooth, killLH_smooth, mulSmoothCLM_smooth, smoothToSphereH_add,
    smoothToSphereH_sub, smoothToSphereH_smul]

/-- Denominator-free planar tracefree Hessian components `(1 + r²) H_1(g)` and `(1 + r²) H_2(g)`. -/
def planarHess1 (g : Pt2 → ℝ) (p : Pt2) : ℝ :=
  (1 + normSq2 p) * ((1 / 2 : ℝ) * (pderivX (pderivX g) p - pderivY (pderivY g) p)) +
    2 * p.1 * pderivX g p - 2 * p.2 * pderivY g p

def planarHess2 (g : Pt2 → ℝ) (p : Pt2) : ℝ :=
  (1 + normSq2 p) * pderivX (pderivY g) p + 2 * p.1 * pderivY g p + 2 * p.2 * pderivX g p

/-- Pointwise chart expression for `tracefreeHessL a b` applied to any `g : Pt2 → ℝ`. -/
def tracefreeHessChart (c : Bool) (a b : Fin 3) (g : Pt2 → ℝ) (p : Pt2) : ℝ :=
  let D_fn : Fin 3 → ℝ := fun i =>
    ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 i j k * (SmoothSphereFn.sphereOmega j).chart c p * killChart c k g p
  (1 / 2 : ℝ) * (killChart c a (killChart c b g) p + killChart c b (killChart c a g) p) -
    (1 / 2 : ℝ) *
      ((if a = b then (1 : ℝ) else 0) -
        (SmoothSphereFn.sphereOmega a).chart c p * (SmoothSphereFn.sphereOmega b).chart c p) *
      (∑ j : Fin 3, killChart c j (killChart c j g) p) +
    (1 / 2 : ℝ) *
      ((SmoothSphereFn.sphereOmega a).chart c p * D_fn b +
       (SmoothSphereFn.sphereOmega b).chart c p * D_fn a)

lemma tracefreeHessL_chart_eq (a b : Fin 3) (f : SmoothSphereFn) (c : Bool) (p : Pt2) :
    (tracefreeHessL a b f).chart c p = tracefreeHessChart c a b (f.chart c) p := by
  have hchart_L : ∀ j : Fin 3, (killL j f).chart c = killChart c j (f.chart c) := fun _ => rfl
  dsimp only [tracefreeHessL, tracefreeHessChart, tangentialGradL]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
    SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.sum_chart,
    sphereLap_apply, killL_chart, hchart_L]
  split_ifs <;> simp [Fin.sum_univ_three] <;> ring

lemma pderivX_congr_nhds {f₁ f₂ : Pt2 → ℝ} {p : Pt2} (h : f₁ =ᶠ[𝓝 p] f₂) :
    pderivX f₁ p = pderivX f₂ p := by
  simp only [pderivX, h.fderiv_eq]

lemma pderivY_congr_nhds {f₁ f₂ : Pt2 → ℝ} {p : Pt2} (h : f₁ =ᶠ[𝓝 p] f₂) :
    pderivY f₁ p = pderivY f₂ p := by
  simp only [pderivY, h.fderiv_eq]

lemma pderivY_pderivX_eq_of_contDiffOn {g : Pt2 → ℝ}
    (hg : ContDiffOn ℝ (2 : WithTop ℕ∞) g openBox2) {p : Pt2} (hp : p ∈ openBox2) :
    pderivY (pderivX g) p = pderivX (pderivY g) p := by
  have hopen := isOpen_openBox2
  have hg2 : ContDiffAt ℝ (2 : WithTop ℕ∞) g p := hg.contDiffAt (hopen.mem_nhds hp)
  have hf1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p := by
    have hcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ g) p :=
      hg2.fderiv_right (m := (1 : ℕ)) (by norm_num)
    exact (hcd1.differentiableAt one_ne_zero).hasFDerivAt
  have hX : pderivX (pderivY g) p = (fderiv ℝ (fderiv ℝ g) p (1, 0)) (0, 1) := by
    have hpy : pderivY g = fun q => fderiv ℝ g q (0, 1) := rfl
    rw [hpy]; unfold pderivX
    have happ : HasFDerivAt (fun q => fderiv ℝ g q (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hf1
    rw [happ.fderiv]; rfl
  have hY : pderivY (pderivX g) p = (fderiv ℝ (fderiv ℝ g) p (0, 1)) (1, 0) := by
    have hpx : pderivX g = fun q => fderiv ℝ g q (1, 0) := rfl
    rw [hpx]; unfold pderivY
    have happ : HasFDerivAt (fun q => fderiv ℝ g q (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hf1
    rw [happ.fderiv]; rfl
  rw [hX, hY]
  exact (hg2.isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))).symm

lemma pderiv_killVec_single (c : Bool) (j : Fin 3) (p : Pt2) :
    pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) ∧
    pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) ∧
    pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) ∧
    pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) := by
  have hd_xy : pderivX (fun q : Pt2 => q.1 * q.2) p = p.2 ∧
      pderivY (fun q : Pt2 => q.1 * q.2) p = p.1 :=
    ⟨by rw [pderivX_mul differentiableAt_fst differentiableAt_snd]; simp,
     by rw [pderivY_mul differentiableAt_fst differentiableAt_snd]; simp⟩
  have hd_mxy : pderivX (fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2)) p = -p.2 ∧
      pderivY (fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2)) p = -p.1 :=
    ⟨by rw [pderivX_mul (differentiableAt_const _) (differentiableAt_fst.fun_mul differentiableAt_snd), hd_xy.1]; simp,
     by rw [pderivY_mul (differentiableAt_const _) (differentiableAt_fst.fun_mul differentiableAt_snd), hd_xy.2]; simp⟩
  have hd_quad : ∀ s0 s1 : ℝ,
      pderivX (fun q : Pt2 => s0 * (q.1 * q.1 - q.2 * q.2 + s1)) p = 2 * s0 * p.1 ∧
      pderivY (fun q : Pt2 => s0 * (q.1 * q.1 - q.2 * q.2 + s1)) p = -2 * s0 * p.2 := by
    intro s0 s1
    have hx2 : DifferentiableAt ℝ (fun q : Pt2 => q.1 * q.1) p :=
      differentiableAt_fst.fun_mul differentiableAt_fst
    have hy2 : DifferentiableAt ℝ (fun q : Pt2 => q.2 * q.2) p :=
      differentiableAt_snd.fun_mul differentiableAt_snd
    constructor
    · rw [pderivX_mul (differentiableAt_const s0) ((hx2.fun_sub hy2).fun_add (differentiableAt_const s1)),
          pderivX_add (hx2.fun_sub hy2) (differentiableAt_const s1),
          pderivX_sub hx2 hy2,
          pderivX_mul differentiableAt_fst differentiableAt_fst,
          pderivX_mul differentiableAt_snd differentiableAt_snd]
      simp; ring
    · rw [pderivY_mul (differentiableAt_const s0) ((hx2.fun_sub hy2).fun_add (differentiableAt_const s1)),
          pderivY_add (hx2.fun_sub hy2) (differentiableAt_const s1),
          pderivY_sub hx2 hy2,
          pderivY_mul differentiableAt_fst differentiableAt_fst,
          pderivY_mul differentiableAt_snd differentiableAt_snd]
      simp; ring
  fin_cases j <;> cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX false 0 = fun q : Pt2 => q.1 * q.2 by ext q; dsimp [killVecX, poleSign]; ring, hd_xy.1]; dsimp [poleSign]; ring
    · rw [show killVecX false 0 = fun q : Pt2 => q.1 * q.2 by ext q; dsimp [killVecX, poleSign]; ring, hd_xy.2]; dsimp [poleSign]; ring
    · rw [show killVecY false 0 = fun q : Pt2 => (-1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + (-1)) by ext q; dsimp [killVecY, poleSign]; ring, (hd_quad (-1/2) (-1)).1]; dsimp [poleSign]; ring
    · rw [show killVecY false 0 = fun q : Pt2 => (-1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + (-1)) by ext q; dsimp [killVecY, poleSign]; ring, (hd_quad (-1/2) (-1)).2]; dsimp [poleSign]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX true 0 = fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2) by ext q; dsimp [killVecX, poleSign]; ring, hd_mxy.1]; dsimp [poleSign]; ring
    · rw [show killVecX true 0 = fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2) by ext q; dsimp [killVecX, poleSign]; ring, hd_mxy.2]; dsimp [poleSign]; ring
    · rw [show killVecY true 0 = fun q : Pt2 => (1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + (-1)) by ext q; dsimp [killVecY, poleSign]; ring, (hd_quad (1/2) (-1)).1]; dsimp [poleSign]; ring
    · rw [show killVecY true 0 = fun q : Pt2 => (1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + (-1)) by ext q; dsimp [killVecY, poleSign]; ring, (hd_quad (1/2) (-1)).2]; dsimp [poleSign]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX false 1 = fun q : Pt2 => (-1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + 1) by ext q; dsimp [killVecX, poleSign]; ring, (hd_quad (-1/2) 1).1]; dsimp [poleSign]; ring
    · rw [show killVecX false 1 = fun q : Pt2 => (-1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + 1) by ext q; dsimp [killVecX, poleSign]; ring, (hd_quad (-1/2) 1).2]; dsimp [poleSign]; ring
    · rw [show killVecY false 1 = fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2) by ext q; dsimp [killVecY, poleSign]; ring, hd_mxy.1]; dsimp [poleSign]; ring
    · rw [show killVecY false 1 = fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2) by ext q; dsimp [killVecY, poleSign]; ring, hd_mxy.2]; dsimp [poleSign]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX true 1 = fun q : Pt2 => (1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + 1) by ext q; dsimp [killVecX, poleSign]; ring, (hd_quad (1/2) 1).1]; dsimp [poleSign]; ring
    · rw [show killVecX true 1 = fun q : Pt2 => (1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + 1) by ext q; dsimp [killVecX, poleSign]; ring, (hd_quad (1/2) 1).2]; dsimp [poleSign]; ring
    · rw [show killVecY true 1 = fun q : Pt2 => q.1 * q.2 by ext q; dsimp [killVecY, poleSign]; ring, hd_xy.1]; dsimp [poleSign]; ring
    · rw [show killVecY true 1 = fun q : Pt2 => q.1 * q.2 by ext q; dsimp [killVecY, poleSign]; ring, hd_xy.2]; dsimp [poleSign]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX false 2 = fun q : Pt2 => 0 - q.2 from funext fun q => by dsimp [killVecX]; ring, pderivX_sub (differentiableAt_const 0) differentiableAt_snd]; simp
    · rw [show killVecX false 2 = fun q : Pt2 => 0 - q.2 from funext fun q => by dsimp [killVecX]; ring, pderivY_sub (differentiableAt_const 0) differentiableAt_snd]; simp
    · change pderivX (fun q : Pt2 => q.1) p = 1; simp
    · change pderivY (fun q : Pt2 => q.1) p = 0; simp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX true 2 = fun q : Pt2 => 0 - q.2 from funext fun q => by dsimp [killVecX]; ring, pderivX_sub (differentiableAt_const 0) differentiableAt_snd]; simp
    · rw [show killVecX true 2 = fun q : Pt2 => 0 - q.2 from funext fun q => by dsimp [killVecX]; ring, pderivY_sub (differentiableAt_const 0) differentiableAt_snd]; simp
    · change pderivX (fun q : Pt2 => q.1) p = 1; simp
    · change pderivY (fun q : Pt2 => q.1) p = 0; simp

lemma killChart_second_expand {g : Pt2 → ℝ} (c : Bool) (i j : Fin 3) {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    killChart c i (killChart c j g) p =
      killVecX c i p *
        (pderivX (killVecX c j) p * pderivX g p + killVecX c j p * pderivX (pderivX g) p +
         pderivX (killVecY c j) p * pderivY g p + killVecY c j p * pderivX (pderivY g) p) +
      killVecY c i p *
        (pderivY (killVecX c j) p * pderivX g p + killVecX c j p * pderivX (pderivY g) p +
         pderivY (killVecY c j) p * pderivY g p + killVecY c j p * pderivY (pderivY g) p) := by
  have hLX : DifferentiableAt ℝ (killVecX c j) p :=
    (contDiff_killVecX c j).differentiable (by simp [smoothOrder]) p
  have hLY : DifferentiableAt ℝ (killVecY c j) p :=
    (contDiff_killVecY c j).differentiable (by simp [smoothOrder]) p
  unfold killChart
  rw [pderivX_add (hLX.fun_mul hdx) (hLY.fun_mul hdy),
      pderivX_mul hLX hdx, pderivX_mul hLY hdy,
      pderivY_add (hLX.fun_mul hdx) (hLY.fun_mul hdy),
      pderivY_mul hLX hdx, pderivY_mul hLY hdy, hsym]
  ring
private lemma tracefreeHessChart_eq_planar_0 (c : Bool) (b : Fin 3) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    (1 + normSq2 p) ^ 2 * tracefreeHessChart c 0 b g p =
      (1 + normSq2 p) *
        (killVecX c 0 p * killVecX c b p * planarHess1 g p +
         (killVecX c 0 p * killVecY c b p + killVecY c 0 p * killVecX c b p) * planarHess2 g p -
         killVecY c 0 p * killVecY c b p * planarHess1 g p) := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hk2 : ∀ i j : Fin 3, killChart c i (killChart c j g) p = _ :=
    fun i j => killChart_second_expand c i j hdx hdy hsym
  have hpv1 : ∀ j, pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).1
  have hpv2 : ∀ j, pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) :=
    fun j => (pderiv_killVec_single c j p).2.1
  have hpv3 : ∀ j, pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) :=
    fun j => (pderiv_killVec_single c j p).2.2.1
  have hpv4 : ∀ j, pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).2.2.2
  have hω0 : (SmoothSphereFn.sphereOmega 0).chart c p = (2 * p.1) / (1 + normSq2 p) := rfl
  have hω1 : (SmoothSphereFn.sphereOmega 1).chart c p = (2 * p.2) / (1 + normSq2 p) := rfl
  have hω2 : (SmoothSphereFn.sphereOmega 2).chart c p =
      (poleSign c * (1 - normSq2 p)) / (1 + normSq2 p) := rfl
  unfold tracefreeHessChart planarHess1 planarHess2
  dsimp only
  simp_rw [hk2]
  simp only [hpv1, hpv2, hpv3, hpv4, Fin.sum_univ_three, killChart]
  generalize pderivX (pderivX g) p = gXX, pderivX (pderivY g) p = gXY,
    pderivY (pderivY g) p = gYY, pderivX g p = gX, pderivY g p = gY
  fin_cases b <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hω0, hω1, hω2, leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
     cases c <;>
       (simp only [killVecX, killVecY, poleSign, Bool.false_eq_true, ↓reduceIte]
        apply eq_of_sub_eq_zero; field_simp [hd]; unfold normSq2; ring))

private lemma tracefreeHessChart_eq_planar_1 (c : Bool) (b : Fin 3) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    (1 + normSq2 p) ^ 2 * tracefreeHessChart c 1 b g p =
      (1 + normSq2 p) *
        (killVecX c 1 p * killVecX c b p * planarHess1 g p +
         (killVecX c 1 p * killVecY c b p + killVecY c 1 p * killVecX c b p) * planarHess2 g p -
         killVecY c 1 p * killVecY c b p * planarHess1 g p) := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hk2 : ∀ i j : Fin 3, killChart c i (killChart c j g) p = _ :=
    fun i j => killChart_second_expand c i j hdx hdy hsym
  have hpv1 : ∀ j, pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).1
  have hpv2 : ∀ j, pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) :=
    fun j => (pderiv_killVec_single c j p).2.1
  have hpv3 : ∀ j, pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) :=
    fun j => (pderiv_killVec_single c j p).2.2.1
  have hpv4 : ∀ j, pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).2.2.2
  have hω0 : (SmoothSphereFn.sphereOmega 0).chart c p = (2 * p.1) / (1 + normSq2 p) := rfl
  have hω1 : (SmoothSphereFn.sphereOmega 1).chart c p = (2 * p.2) / (1 + normSq2 p) := rfl
  have hω2 : (SmoothSphereFn.sphereOmega 2).chart c p =
      (poleSign c * (1 - normSq2 p)) / (1 + normSq2 p) := rfl
  unfold tracefreeHessChart planarHess1 planarHess2
  dsimp only
  simp_rw [hk2]
  simp only [hpv1, hpv2, hpv3, hpv4, Fin.sum_univ_three, killChart]
  generalize pderivX (pderivX g) p = gXX, pderivX (pderivY g) p = gXY,
    pderivY (pderivY g) p = gYY, pderivX g p = gX, pderivY g p = gY
  fin_cases b <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hω0, hω1, hω2, leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
     cases c <;>
       (simp only [killVecX, killVecY, poleSign, Bool.false_eq_true, ↓reduceIte]
        apply eq_of_sub_eq_zero; field_simp [hd]; unfold normSq2; ring))

private lemma tracefreeHessChart_eq_planar_2 (c : Bool) (b : Fin 3) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    (1 + normSq2 p) ^ 2 * tracefreeHessChart c 2 b g p =
      (1 + normSq2 p) *
        (killVecX c 2 p * killVecX c b p * planarHess1 g p +
         (killVecX c 2 p * killVecY c b p + killVecY c 2 p * killVecX c b p) * planarHess2 g p -
         killVecY c 2 p * killVecY c b p * planarHess1 g p) := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hk2 : ∀ i j : Fin 3, killChart c i (killChart c j g) p = _ :=
    fun i j => killChart_second_expand c i j hdx hdy hsym
  have hpv1 : ∀ j, pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).1
  have hpv2 : ∀ j, pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) :=
    fun j => (pderiv_killVec_single c j p).2.1
  have hpv3 : ∀ j, pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) :=
    fun j => (pderiv_killVec_single c j p).2.2.1
  have hpv4 : ∀ j, pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).2.2.2
  have hω0 : (SmoothSphereFn.sphereOmega 0).chart c p = (2 * p.1) / (1 + normSq2 p) := rfl
  have hω1 : (SmoothSphereFn.sphereOmega 1).chart c p = (2 * p.2) / (1 + normSq2 p) := rfl
  have hω2 : (SmoothSphereFn.sphereOmega 2).chart c p =
      (poleSign c * (1 - normSq2 p)) / (1 + normSq2 p) := rfl
  unfold tracefreeHessChart planarHess1 planarHess2
  dsimp only
  simp_rw [hk2]
  simp only [hpv1, hpv2, hpv3, hpv4, Fin.sum_univ_three, killChart]
  generalize pderivX (pderivX g) p = gXX, pderivX (pderivY g) p = gXY,
    pderivY (pderivY g) p = gYY, pderivX g p = gX, pderivY g p = gY
  fin_cases b <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hω0, hω1, hω2, leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
     cases c <;>
       (simp only [killVecX, killVecY, poleSign, Bool.false_eq_true, ↓reduceIte]
        apply eq_of_sub_eq_zero; field_simp [hd]; unfold normSq2; ring))

lemma tracefreeHessChart_eq_planar (c : Bool) (a b : Fin 3) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    (1 + normSq2 p) ^ 2 * tracefreeHessChart c a b g p =
      (1 + normSq2 p) *
        (killVecX c a p * killVecX c b p * planarHess1 g p +
         (killVecX c a p * killVecY c b p + killVecY c a p * killVecX c b p) * planarHess2 g p -
         killVecY c a p * killVecY c b p * planarHess1 g p) := by
  fin_cases a
  · exact tracefreeHessChart_eq_planar_0 c b hdx hdy hsym
  · exact tracefreeHessChart_eq_planar_1 c b hdx hdy hsym
  · exact tracefreeHessChart_eq_planar_2 c b hdx hdy hsym
private lemma sum_tracefreeHessChart_sq_eq_1 (c : Bool) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    8 * (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessChart c a b g p) ^ 2) =
      (1 + normSq2 p) ^ 2 * (planarHess1 g p ^ 2 + planarHess2 g p ^ 2) := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hd2 : (1 + normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hS : ∀ a b : Fin 3, tracefreeHessChart c a b g p =
      (killVecX c a p * killVecX c b p * planarHess1 g p +
       (killVecX c a p * killVecY c b p + killVecY c a p * killVecX c b p) * planarHess2 g p -
       killVecY c a p * killVecY c b p * planarHess1 g p) / (1 + normSq2 p) := by
    intro a b
    have h := tracefreeHessChart_eq_planar c a b hdx hdy hsym
    rw [eq_div_iff hd]
    apply mul_left_cancel₀ hd
    linarith
  simp_rw [hS]
  simp only [Fin.sum_univ_three]
  generalize planarHess1 g p = A
  generalize planarHess2 g p = B
  cases c <;>
    (simp only [killVecX, killVecY, poleSign, Bool.false_eq_true, ↓reduceIte]
     apply eq_of_sub_eq_zero
     field_simp [hd, hd2]
     unfold normSq2
     ring)

private lemma sum_tracefreeHessChart_sq_eq_2 (c : Bool) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    8 * ((∑ i : Fin 3, ∑ j : Fin 3, (killChart c i (killChart c j g) p) ^ 2) -
      (1 / 2 : ℝ) * (∑ i : Fin 3, killChart c i (killChart c i g) p) ^ 2 -
      (∑ j : Fin 3, (killChart c j g p) ^ 2)) =
    (1 + normSq2 p) ^ 2 * (planarHess1 g p ^ 2 + planarHess2 g p ^ 2) := by
  have hk2 : ∀ i j : Fin 3, killChart c i (killChart c j g) p = _ :=
    fun i j => killChart_second_expand c i j hdx hdy hsym
  have hpv1 : ∀ j, pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).1
  have hpv2 : ∀ j, pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) :=
    fun j => (pderiv_killVec_single c j p).2.1
  have hpv3 : ∀ j, pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) :=
    fun j => (pderiv_killVec_single c j p).2.2.1
  have hpv4 : ∀ j, pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).2.2.2
  unfold planarHess1 planarHess2
  simp_rw [hk2]
  simp only [hpv1, hpv2, hpv3, hpv4, Fin.sum_univ_three, killChart,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  generalize pderivX (pderivX g) p = gXX
  generalize pderivX (pderivY g) p = gXY
  generalize pderivY (pderivY g) p = gYY
  generalize pderivX g p = gX
  generalize pderivY g p = gY
  cases c <;>
    (simp only [killVecX, killVecY, poleSign, normSq2, Bool.false_eq_true, ↓reduceIte]
     ring)

lemma sum_tracefreeHessChart_sq_eq (c : Bool) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    8 * (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessChart c a b g p) ^ 2) =
      (1 + normSq2 p) ^ 2 * (planarHess1 g p ^ 2 + planarHess2 g p ^ 2) ∧
    (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessChart c a b g p) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, (killChart c i (killChart c j g) p) ^ 2) -
        (1 / 2 : ℝ) * (∑ i : Fin 3, killChart c i (killChart c i g) p) ^ 2 -
        (∑ j : Fin 3, (killChart c j g p) ^ 2) := by
  have h1 := sum_tracefreeHessChart_sq_eq_1 c hdx hdy hsym
  have h2 := sum_tracefreeHessChart_sq_eq_2 c hdx hdy hsym
  exact ⟨h1, by linarith⟩

lemma sphereIntegral_sum_tracefreeHessL_sq (f : SmoothSphereFn) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      sphereIntegral ((tracefreeHessL a b f) * (tracefreeHessL a b f))) =
    sphereIntegral (f * ((1 / 2 : ℝ) •
      (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f))) := by
  have hpt :
      (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessL a b f) * (tracefreeHessL a b f)) =
      (∑ i : Fin 3, ∑ j : Fin 3, (killL i (killL j f)) * (killL i (killL j f))) -
        (1 / 2 : ℝ) • ((sphereLap f) * (sphereLap f)) -
        (∑ j : Fin 3, (killL j f) * (killL j f)) := by
    ext c p
    have hchart_L : ∀ j : Fin 3, (killL j f).chart c = killChart c j (f.chart c) := fun _ => rfl
    simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
      SmoothSphereFn.mul_chart, tracefreeHessL_chart_eq, sphereLap_apply, killL_chart]
    simp_rw [hchart_L]
    have hdx : DifferentiableAt ℝ (pderivX (f.chart c)) p :=
      (contDiff_smooth_pderivX (f.smooth c)).differentiable (by simp [smoothOrder]) p
    have hdy : DifferentiableAt ℝ (pderivY (f.chart c)) p :=
      (contDiff_smooth_pderivY (f.smooth c)).differentiable (by simp [smoothOrder]) p
    have hsym := (pderivX_pderivY_comm (f.smooth c) p).symm
    have h := (sum_tracefreeHessChart_sq_eq c hdx hdy hsym).2
    simpa only [sq] using h
  have hsum_int :
      (∑ a : Fin 3, ∑ b : Fin 3,
        sphereIntegral ((tracefreeHessL a b f) * (tracefreeHessL a b f))) =
      sphereIntegral
        (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessL a b f) * (tracefreeHessL a b f)) := by
    change _ = sphereIntegralLM _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]; rfl
  rw [hsum_int, hpt]
  have hint_LL :
      sphereIntegral (∑ i : Fin 3, ∑ j : Fin 3, (killL i (killL j f)) * (killL i (killL j f))) =
      sphereIntegral ((sphereLap f) * (sphereLap f)) := by
    trans ∑ j : Fin 3, ∑ i : Fin 3,
        sphereIntegral ((killL i (killL j f)) * (killL i (killL j f)))
    · change sphereIntegralLM _ = _
      rw [map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]; rfl
    · trans ∑ j : Fin 3, (-sphereIntegral ((killL j f) * (killL j (sphereLap f))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans -(∑ i : Fin 3, sphereIntegral ((killL j f) * (killL i (killL i (killL j f)))))
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sphereIntegral_killL_mul i (killL j f) (killL i (killL j f)), mul_comm]
        · congr 1
          rw [killL_sphereLap_comm j f, sphereLap_apply, Finset.mul_sum]
          change _ = sphereIntegralLM _
          rw [map_sum]; rfl
      · rw [Finset.sum_neg_distrib]
        trans -(∑ j : Fin 3, (-sphereIntegral (f * (killL j (killL j (sphereLap f))))))
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sphereIntegral_killL_mul j f (killL j (sphereLap f))]
        · rw [Finset.sum_neg_distrib, neg_neg]
          trans sphereIntegral (f * sphereLap (sphereLap f))
          · rw [sphereLap_apply (sphereLap f), Finset.mul_sum]
            change _ = sphereIntegralLM _
            rw [map_sum]; rfl
          · rw [mul_comm f (sphereLap (sphereLap f)), sphereIntegral_sphereLap_symm]
  have hint_L :
      sphereIntegral (∑ j : Fin 3, (killL j f) * (killL j f)) =
      -sphereIntegral (f * (sphereLap f)) := by
    trans ∑ j : Fin 3, sphereIntegral ((killL j f) * (killL j f))
    · change sphereIntegralLM _ = _; rw [map_sum]; rfl
    · trans ∑ j : Fin 3, (-sphereIntegral (f * (killL j (killL j f))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [sphereIntegral_killL_mul j f (killL j f), mul_comm]
      · rw [Finset.sum_neg_distrib]
        congr 1
        rw [sphereLap_apply, Finset.mul_sum]
        change _ = sphereIntegralLM _; rw [map_sum]; rfl
  change sphereIntegralLM _ = sphereIntegralLM _
  rw [map_sub, map_sub, map_smul]
  simp only [sphereIntegralLM_apply, smul_eq_mul, hint_LL, hint_L]
  have hrhs :
      sphereIntegral (f * ((1 / 2 : ℝ) • (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f))) =
      (1 / 2 : ℝ) * sphereIntegral ((sphereLap f) * (sphereLap f)) +
        sphereIntegral (f * (sphereLap f)) := by
    have hexp :
        f * ((1 / 2 : ℝ) • (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f)) =
        (1 / 2 : ℝ) • (f * sphereLap (sphereLap f)) + f * (sphereLap f) := by
      ext c p; simp; ring
    rw [hexp]
    change sphereIntegralLM _ = _
    rw [map_add, map_smul]
    simp only [sphereIntegralLM_apply, smul_eq_mul]
    rw [mul_comm f (sphereLap (sphereLap f)), sphereIntegral_sphereLap_symm]
  rw [hrhs]
  ring

/-- Global spin-2 biharmonic operator `(1/2) Δ_γ (Δ_γ + 2) = (1/2) ((1 - Δ_γ)² - 4 (1 - Δ_γ) + 3)`
on `SphereH (s + 4) →L[ℝ] SphereH s`. -/
def biharmonicSpin2H (s : ℕ) : SphereH (s + 4) →L[ℝ] SphereH s :=
  (1 / 2 : ℝ) •
    ((oneSubSphereLapCLM s).comp (oneSubSphereLapCLM (s + 2)) -
     (4 : ℝ) • ((oneSubSphereLapCLM s).comp (sphereIncl (s + 4) (s + 2) (by omega))) +
     (3 : ℝ) • sphereIncl (s + 4) s (by omega))

@[simp] lemma biharmonicSpin2H_smooth (s : ℕ) (f : SmoothSphereFn) :
    biharmonicSpin2H s (smoothToSphereH (s + 4) f) =
      smoothToSphereH s ((1 / 2 : ℝ) • (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f)) := by
  unfold biharmonicSpin2H
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    oneSubSphereLapCLM_smooth, sphereIncl_smooth, map_sub,
    ← smoothToSphereH_sub, ← smoothToSphereH_add, ← smoothToSphereH_smul]
  congr 1
  ext c p; simp; ring

lemma biharmonicSpin2H_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (biharmonicSpin2H r).comp (sphereIncl (s + 4) (r + 4) (by omega)) =
      (sphereIncl s r hrs).comp (biharmonicSpin2H s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma inner_biharmonicSpin2H_zero (u : SphereH 4) :
    inner ℝ (sphereIncl 4 0 (by omega) u) (biharmonicSpin2H 0 u) =
      ∑ a : Fin 3, ∑ b : Fin 3, ‖tracefreeHessLH a b 0 (sphereIncl 4 2 (by omega) u)‖ ^ 2 := by
  let Φ₁ : SphereH 4 → ℝ := fun w =>
    inner ℝ (sphereIncl 4 0 (by omega) w) (biharmonicSpin2H 0 w)
  let Φ₂ : SphereH 4 → ℝ := fun w =>
    ∑ a : Fin 3, ∑ b : Fin 3, ‖tracefreeHessLH a b 0 (sphereIncl 4 2 (by omega) w)‖ ^ 2
  refine congrFun (eq_of_smoothToSphereH_eq
    ((sphereIncl 4 0 _).continuous.inner (biharmonicSpin2H 0).continuous)
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_norm.comp ((tracefreeHessLH a b 0).comp (sphereIncl 4 2 _)).continuous).pow 2)
    fun f => ?_) u
  dsimp [Φ₁, Φ₂]
  simp only [sphereIncl_smooth, biharmonicSpin2H_smooth, tracefreeHessLH_smooth,
    inner_smoothToSphereH, norm_sq_smoothToSphereH, sphereSobolevInner]
  exact (sphereIntegral_sum_tracefreeHessL_sq f).symm

lemma tracefreeHessLH_comp_incl (a b : Fin 3) (s r : ℕ) (hrs : r ≤ s) :
    (tracefreeHessLH a b r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (tracefreeHessLH a b s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma evalChartH_tracefreeHessLH_openBox2 (a b : Fin 3) (w : SphereH 6)
    (c : Bool) {p : Pt2} (hp : p ∈ openBox2) :
    evalChartH 4 (by omega) (tracefreeHessLH a b 4 w) c p =
      tracefreeHessChart c a b (evalChartH 6 (by omega) w c) p := by
  have hp_box := openBox2_subset_box2 hp
  have hlin : ∀ (u₁ u₂ : SphereH 4),
      evalChartH 4 (by omega) (u₁ + u₂) c p =
        evalChartH 4 (by omega) u₁ c p + evalChartH 4 (by omega) u₂ c p := by
    intro u₁ u₂; simp [evalChartH_eq_box _ _ _ _ hp_box, map_add]
  have hsub : ∀ (u₁ u₂ : SphereH 4),
      evalChartH 4 (by omega) (u₁ - u₂) c p =
        evalChartH 4 (by omega) u₁ c p - evalChartH 4 (by omega) u₂ c p := by
    intro u₁ u₂; simp [evalChartH_eq_box _ _ _ _ hp_box, map_sub]
  have hsmul : ∀ (r : ℝ) (u : SphereH 4),
      evalChartH 4 (by omega) (r • u) c p = r * evalChartH 4 (by omega) u c p := by
    intro r u; simp [evalChartH_eq_box _ _ _ _ hp_box, map_smul]
  have hsum : ∀ (S : Finset (Fin 3)) (T : Fin 3 → SphereH 4),
      evalChartH 4 (by omega) (∑ i ∈ S, T i) c p =
        ∑ i ∈ S, evalChartH 4 (by omega) (T i) c p := by
    intro S T
    rw [evalChartH_eq_box _ _ _ _ hp_box, map_sum]
    refine Finset.sum_congr rfl fun i _ => (evalChartH_eq_box _ _ _ _ hp_box).symm
  have hk2 : ∀ (i j : Fin 3),
      evalChartH 4 (by omega) (killLH i 4 (killLH j 5 w)) c p =
        killChart c i (killChart c j (evalChartH 6 (by omega) w c)) p := by
    intro i j
    rw [evalChartH_killLH_eq_killChart (by omega : 2 ≤ 4) i (killLH j 5 w) c hp]
    have hev : evalChartH 5 (by omega) (killLH j 5 w) c =ᶠ[𝓝 p]
        killChart c j (evalChartH 6 (by omega) w c) := by
      filter_upwards [isOpen_openBox2.mem_nhds hp] with q hq
      exact evalChartH_killLH_eq_killChart (by omega : 2 ≤ 5) j w c hq
    simp only [killChart, pderivX_congr_nhds hev, pderivY_congr_nhds hev]
  have hk1 : ∀ k : Fin 3,
      evalChartH 4 (by omega) (killLH k 4 (sphereIncl 6 5 (by omega) w)) c p =
        killChart c k (evalChartH 6 (by omega) w c) p := by
    intro k
    rw [evalChartH_killLH_eq_killChart (by omega : 2 ≤ 4) k (sphereIncl 6 5 (by omega) w) c hp]
    have hfn : evalChartH 5 (by omega) (sphereIncl 6 5 (by omega) w) c =
        evalChartH 6 (by omega) w c :=
      funext fun q => evalChartH_sphereIncl (by omega) (by omega) w c q
    rw [hfn]
  have hD : ∀ i : Fin 3,
      evalChartH 4 (by omega) (tangentialGradLH i 4 (sphereIncl 6 5 (by omega) w)) c p =
        ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 i j k * (SmoothSphereFn.sphereOmega j).chart c p *
            killChart c k (evalChartH 6 (by omega) w c) p := by
    intro i
    unfold tangentialGradLH
    rw [_root_.sum_apply, hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.sum_apply, hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, hsmul, evalChartH_mulSmoothCLM (by omega) _ _ c p, hk1 k]
    ring
  change evalChartH 4 (by omega)
      ((1 / 2 : ℝ) • (killLH a 4 (killLH b 5 w) + killLH b 4 (killLH a 5 w)) -
        (1 / 2 : ℝ) • mulSmoothCLM
          ((if a = b then (1 : SmoothSphereFn) else 0) -
            SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega b) 4 (sphereLapH 4 w) +
        (1 / 2 : ℝ) •
          (mulSmoothCLM (SmoothSphereFn.sphereOmega a) 4
            (tangentialGradLH b 4 (sphereIncl 6 5 (by omega) w)) +
           mulSmoothCLM (SmoothSphereFn.sphereOmega b) 4
            (tangentialGradLH a 4 (sphereIncl 6 5 (by omega) w)))) c p =
    tracefreeHessChart c a b (evalChartH 6 (by omega) w c) p
  unfold tracefreeHessChart
  rw [hlin, hsub, hsmul, hsmul, hsmul, hlin, hlin,
      evalChartH_mulSmoothCLM (by omega),
      evalChartH_mulSmoothCLM (by omega),
      evalChartH_mulSmoothCLM (by omega),
      hk2 a b, hk2 b a, hD b, hD a]
  unfold sphereLapH
  rw [_root_.sum_apply, hsum]
  simp only [ContinuousLinearMap.comp_apply, hk2, SmoothSphereFn.sub_chart,
    SmoothSphereFn.mul_chart]
  split_ifs <;> simp <;> ring

lemma weighted_planar_hess_identities {g : Pt2 → ℝ}
    (hg : ContDiffOn ℝ (2 : WithTop ℕ∞) g openBox2) {p : Pt2} (hp : p ∈ openBox2) :
    let ft : Pt2 → ℝ := fun q => (1 + normSq2 q) * g q
    pderivX (pderivX ft) p - pderivY (pderivY ft) p = 2 * planarHess1 g p ∧
    pderivX (pderivY ft) p = planarHess2 g p := by
  intro ft
  have hopen := isOpen_openBox2
  have hg_diff : ∀ q ∈ openBox2, DifferentiableAt ℝ g q := fun q hq =>
    ((hg.contDiffAt (hopen.mem_nhds hq)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
  have hg1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ g) openBox2 := fun q hq => by
    have hcd2 : ContDiffAt ℝ (2 : WithTop ℕ∞) g q := hg.contDiffAt (hopen.mem_nhds hq)
    exact (hcd2.fderiv_right (m := (1 : ℕ)) (by norm_num)).contDiffWithinAt
  have hdx_diff : DifferentiableAt ℝ (pderivX g) p := by
    have hpx : pderivX g = fun q => fderiv ℝ g q (1, 0) := rfl
    rw [hpx]
    exact ((hg1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hdy_diff : DifferentiableAt ℝ (pderivY g) p := by
    have hpy : pderivY g = fun q => fderiv ℝ g q (0, 1) := rfl
    rw [hpy]
    exact ((hg1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hsym := pderivY_pderivX_eq_of_contDiffOn hg hp
  have hw_diff : ∀ q : Pt2, DifferentiableAt ℝ (fun r : Pt2 => 1 + normSq2 r) q :=
    fun q => (differentiableAt_const (1 : ℝ)).fun_add (differentiable_normSq2 q)
  have hft_X_ev : pderivX ft =ᶠ[𝓝 p]
      fun q => 2 * q.1 * g q + (1 + normSq2 q) * pderivX g q := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    dsimp [ft]
    rw [pderivX_mul (hw_diff q) (hg_diff q hq),
        pderivX_add (differentiableAt_const 1) (differentiable_normSq2 q)]
    simp
  have hft_Y_ev : pderivY ft =ᶠ[𝓝 p]
      fun q => 2 * q.2 * g q + (1 + normSq2 q) * pderivY g q := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    dsimp [ft]
    rw [pderivY_mul (hw_diff q) (hg_diff q hq),
        pderivY_add (differentiableAt_const 1) (differentiable_normSq2 q)]
    simp
  have hXX : pderivX (pderivX ft) p =
      2 * g p + 4 * p.1 * pderivX g p + (1 + normSq2 p) * pderivX (pderivX g) p := by
    rw [pderivX_congr_nhds hft_X_ev]
    have h2x : DifferentiableAt ℝ (fun q : Pt2 => 2 * q.1) p :=
      (differentiableAt_const 2).fun_mul differentiableAt_fst
    rw [pderivX_add (h2x.fun_mul (hg_diff p hp)) ((hw_diff p).fun_mul hdx_diff),
        pderivX_mul h2x (hg_diff p hp),
        pderivX_mul (differentiableAt_const 2) differentiableAt_fst,
        pderivX_mul (hw_diff p) hdx_diff,
        pderivX_add (differentiableAt_const 1) (differentiable_normSq2 p)]
    simp; ring
  have hYY : pderivY (pderivY ft) p =
      2 * g p + 4 * p.2 * pderivY g p + (1 + normSq2 p) * pderivY (pderivY g) p := by
    rw [pderivY_congr_nhds hft_Y_ev]
    have h2y : DifferentiableAt ℝ (fun q : Pt2 => 2 * q.2) p :=
      (differentiableAt_const 2).fun_mul differentiableAt_snd
    rw [pderivY_add (h2y.fun_mul (hg_diff p hp)) ((hw_diff p).fun_mul hdy_diff),
        pderivY_mul h2y (hg_diff p hp),
        pderivY_mul (differentiableAt_const 2) differentiableAt_snd,
        pderivY_mul (hw_diff p) hdy_diff,
        pderivY_add (differentiableAt_const 1) (differentiable_normSq2 p)]
    simp; ring
  have hXY : pderivX (pderivY ft) p =
      2 * p.2 * pderivX g p + 2 * p.1 * pderivY g p + (1 + normSq2 p) * pderivX (pderivY g) p := by
    rw [pderivX_congr_nhds hft_Y_ev]
    have h2y : DifferentiableAt ℝ (fun q : Pt2 => 2 * q.2) p :=
      (differentiableAt_const 2).fun_mul differentiableAt_snd
    rw [pderivX_add (h2y.fun_mul (hg_diff p hp)) ((hw_diff p).fun_mul hdy_diff),
        pderivX_mul h2y (hg_diff p hp),
        pderivX_mul (differentiableAt_const 2) differentiableAt_snd,
        pderivX_mul (hw_diff p) hdy_diff,
        pderivX_add (differentiableAt_const 1) (differentiable_normSq2 p)]
    simp; ring
  have _ := hsym
  rw [hXX, hYY, hXY]
  unfold planarHess1 planarHess2
  constructor <;> ring

lemma quadratic_on_openBox2_of_hess_zero {ft : Pt2 → ℝ}
    (hft : ContDiffOn ℝ (3 : WithTop ℕ∞) ft openBox2)
    (hdiff : ∀ p ∈ openBox2, pderivX (pderivX ft) p - pderivY (pderivY ft) p = 0)
    (hmix : ∀ p ∈ openBox2, pderivX (pderivY ft) p = 0) :
    ∀ p ∈ openBox2,
      ft p = ft (0, 0) + pderivX ft (0, 0) * p.1 + pderivY ft (0, 0) * p.2 +
        ((1 / 2 : ℝ) * pderivX (pderivX ft) (0, 0)) * normSq2 p := by
  have hopen := isOpen_openBox2
  have hft2 : ContDiffOn ℝ (2 : WithTop ℕ∞) ft openBox2 :=
    hft.of_le (by norm_num)
  have hdx_cd : ContDiffOn ℝ (2 : WithTop ℕ∞) (pderivX ft) openBox2 := by
    have hpx : pderivX ft = fun q => fderiv ℝ ft q (1, 0) := rfl
    rw [hpx]
    refine ContDiffOn.clm_apply (fun q hq => ?_) contDiffOn_const
    exact ((hft.contDiffAt (hopen.mem_nhds hq)).fderiv_right (m := (2 : ℕ))
      (by norm_num)).contDiffWithinAt
  have hdy_cd : ContDiffOn ℝ (2 : WithTop ℕ∞) (pderivY ft) openBox2 := by
    have hpy : pderivY ft = fun q => fderiv ℝ ft q (0, 1) := rfl
    rw [hpy]
    refine ContDiffOn.clm_apply (fun q hq => ?_) contDiffOn_const
    exact ((hft.contDiffAt (hopen.mem_nhds hq)).fderiv_right (m := (2 : ℕ))
      (by norm_num)).contDiffWithinAt
  have hdxx_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) (pderivX (pderivX ft)) openBox2 := by
    have hpx : pderivX (pderivX ft) = fun q => fderiv ℝ (pderivX ft) q (1, 0) := rfl
    rw [hpx]
    refine ContDiffOn.clm_apply (fun q hq => ?_) contDiffOn_const
    exact ((hdx_cd.contDiffAt (hopen.mem_nhds hq)).fderiv_right (m := (1 : ℕ))
      (by norm_num)).contDiffWithinAt
  have hmix_yx : ∀ q ∈ openBox2, pderivY (pderivX ft) q = 0 := fun q hq => by
    rw [pderivY_pderivX_eq_of_contDiffOn hft2 hq, hmix q hq]
  have hdxx_const : ∀ p ∈ openBox2, pderivX (pderivX ft) p = pderivX (pderivX ft) (0, 0) := by
    refine eq_at_origin_on_openBox2_of_pderiv_zero
      (fun q hq => (hdxx_cd.contDiffAt (hopen.mem_nhds hq)).differentiableAt one_ne_zero)
      (fun q hq => ?_) (fun q hq => ?_)
    · have hev1 : pderivX (pderivX ft) =ᶠ[𝓝 q] pderivY (pderivY ft) := by
        filter_upwards [hopen.mem_nhds hq] with r hr
        linarith [hdiff r hr]
      rw [pderivX_congr_nhds hev1]
      rw [← pderivY_pderivX_eq_of_contDiffOn hdy_cd hq]
      have hev2 : pderivX (pderivY ft) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hq] with r hr; exact hmix r hr
      rw [pderivY_congr_nhds hev2]; simp
    · rw [pderivY_pderivX_eq_of_contDiffOn hdx_cd hq]
      have hev2 : pderivY (pderivX ft) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hq] with r hr; exact hmix_yx r hr
      rw [pderivX_congr_nhds hev2]; simp
  let a0 := ft (0, 0)
  let a1 := pderivX ft (0, 0)
  let a2 := pderivY ft (0, 0)
  let c2 := (1 / 2 : ℝ) * pderivX (pderivX ft) (0, 0)
  let P : Pt2 → ℝ := fun q => a0 + a1 * q.1 + a2 * q.2 + c2 * normSq2 q
  have hP_diff : ∀ q : Pt2, DifferentiableAt ℝ P q := fun q => by
    dsimp [P]
    exact (((differentiableAt_const a0).fun_add
      ((differentiableAt_const a1).fun_mul differentiableAt_fst)).fun_add
      ((differentiableAt_const a2).fun_mul differentiableAt_snd)).fun_add
      ((differentiableAt_const c2).fun_mul (differentiable_normSq2 q))
  have hPX : ∀ q : Pt2, pderivX P q = a1 + 2 * c2 * q.1 := fun q => by
    dsimp [P]
    rw [pderivX_add (((differentiableAt_const a0).fun_add
          ((differentiableAt_const a1).fun_mul differentiableAt_fst)).fun_add
          ((differentiableAt_const a2).fun_mul differentiableAt_snd))
          ((differentiableAt_const c2).fun_mul (differentiable_normSq2 q)),
        pderivX_add ((differentiableAt_const a0).fun_add
          ((differentiableAt_const a1).fun_mul differentiableAt_fst))
          ((differentiableAt_const a2).fun_mul differentiableAt_snd),
        pderivX_add (differentiableAt_const a0)
          ((differentiableAt_const a1).fun_mul differentiableAt_fst),
        pderivX_mul (differentiableAt_const a1) differentiableAt_fst,
        pderivX_mul (differentiableAt_const a2) differentiableAt_snd,
        pderivX_mul (differentiableAt_const c2) (differentiable_normSq2 q)]
    simp; ring
  have hPY : ∀ q : Pt2, pderivY P q = a2 + 2 * c2 * q.2 := fun q => by
    dsimp [P]
    rw [pderivY_add (((differentiableAt_const a0).fun_add
          ((differentiableAt_const a1).fun_mul differentiableAt_fst)).fun_add
          ((differentiableAt_const a2).fun_mul differentiableAt_snd))
          ((differentiableAt_const c2).fun_mul (differentiable_normSq2 q)),
        pderivY_add ((differentiableAt_const a0).fun_add
          ((differentiableAt_const a1).fun_mul differentiableAt_fst))
          ((differentiableAt_const a2).fun_mul differentiableAt_snd),
        pderivY_add (differentiableAt_const a0)
          ((differentiableAt_const a1).fun_mul differentiableAt_fst),
        pderivY_mul (differentiableAt_const a1) differentiableAt_fst,
        pderivY_mul (differentiableAt_const a2) differentiableAt_snd,
        pderivY_mul (differentiableAt_const c2) (differentiable_normSq2 q)]
    simp; ring
  let G : Pt2 → ℝ := fun q => ft q - P q
  have hft_diff : ∀ q ∈ openBox2, DifferentiableAt ℝ ft q := fun q hq =>
    ((hft2.contDiffAt (hopen.mem_nhds hq)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
  have hdx_diff : ∀ q ∈ openBox2, DifferentiableAt ℝ (pderivX ft) q := fun q hq =>
    ((hdx_cd.contDiffAt (hopen.mem_nhds hq)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
  have hdy_diff : ∀ q ∈ openBox2, DifferentiableAt ℝ (pderivY ft) q := fun q hq =>
    ((hdy_cd.contDiffAt (hopen.mem_nhds hq)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
  have hGX : ∀ p ∈ openBox2, pderivX G p = 0 := by
    have hGX_fn : ∀ q ∈ openBox2, pderivX G q = pderivX ft q - (a1 + 2 * c2 * q.1) := fun q hq => by
      dsimp [G]
      rw [pderivX_sub (hft_diff q hq) (hP_diff q), hPX q]
    have hlin_zero : ∀ p ∈ openBox2, pderivX ft p - (a1 + 2 * c2 * p.1) = 0 := by
      have h0_val : pderivX ft (0, 0) - (a1 + 2 * c2 * (0 : ℝ)) = 0 := by
        dsimp [a1]; ring
      intro p hp
      rw [← h0_val]
      refine eq_at_origin_on_openBox2_of_pderiv_zero
        (fun q hq => (hdx_diff q hq).fun_sub
          ((differentiableAt_const a1).fun_add
            ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst)))
        (fun q hq => ?_) (fun q hq => ?_) p hp
      · rw [pderivX_sub (hdx_diff q hq)
              ((differentiableAt_const a1).fun_add
                ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst)),
            pderivX_add (differentiableAt_const a1)
              ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst),
            pderivX_mul (differentiableAt_const (2 * c2)) differentiableAt_fst,
            hdxx_const q hq]
        dsimp [c2]; simp only [pderivX_fst, pderivX_const]; ring
      · rw [pderivY_sub (hdx_diff q hq)
              ((differentiableAt_const a1).fun_add
                ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst)),
            pderivY_add (differentiableAt_const a1)
              ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst),
            pderivY_mul (differentiableAt_const (2 * c2)) differentiableAt_fst,
            hmix_yx q hq]
        simp
    intro p hp; rw [hGX_fn p hp, hlin_zero p hp]
  have hGY : ∀ p ∈ openBox2, pderivY G p = 0 := by
    have hGY_fn : ∀ q ∈ openBox2, pderivY G q = pderivY ft q - (a2 + 2 * c2 * q.2) := fun q hq => by
      dsimp [G]
      rw [pderivY_sub (hft_diff q hq) (hP_diff q), hPY q]
    have hlin_zero : ∀ p ∈ openBox2, pderivY ft p - (a2 + 2 * c2 * p.2) = 0 := by
      have h0_val : pderivY ft (0, 0) - (a2 + 2 * c2 * (0 : ℝ)) = 0 := by
        dsimp [a2]; ring
      intro p hp
      rw [← h0_val]
      refine eq_at_origin_on_openBox2_of_pderiv_zero
        (fun q hq => (hdy_diff q hq).fun_sub
          ((differentiableAt_const a2).fun_add
            ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd)))
        (fun q hq => ?_) (fun q hq => ?_) p hp
      · rw [pderivX_sub (hdy_diff q hq)
              ((differentiableAt_const a2).fun_add
                ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd)),
            pderivX_add (differentiableAt_const a2)
              ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd),
            pderivX_mul (differentiableAt_const (2 * c2)) differentiableAt_snd,
            hmix q hq]
        simp
      · rw [pderivY_sub (hdy_diff q hq)
              ((differentiableAt_const a2).fun_add
                ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd)),
            pderivY_add (differentiableAt_const a2)
              ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd),
            pderivY_mul (differentiableAt_const (2 * c2)) differentiableAt_snd]
        have hyy : pderivY (pderivY ft) q = pderivX (pderivX ft) (0, 0) := by
          linarith [hdiff q hq, hdxx_const q hq]
        rw [hyy]; dsimp [c2]; simp only [pderivY_snd, pderivY_const]; ring
    intro p hp; rw [hGY_fn p hp, hlin_zero p hp]
  intro p hp
  have hG0 : G (0, 0) = 0 := by dsimp [G, P, a0, normSq2]; ring
  have hGp : G p = G (0, 0) :=
    eq_at_origin_on_openBox2_of_pderiv_zero
      (fun q hq => (hft_diff q hq).fun_sub (hP_diff q)) hGX hGY p hp
  rw [hG0] at hGp
  exact sub_eq_zero.mp hGp

lemma halfTurnCLM_biharmonicSpin2H (s : ℕ) (u : SphereH (s + 4)) :
    halfTurnCLM s (biharmonicSpin2H s u) = biharmonicSpin2H s (halfTurnCLM (s + 4) u) := by
  unfold biharmonicSpin2H
  simp [map_smul, map_add, map_sub, halfTurnCLM_oneSubSphereLapCLM, halfTurnCLM_sphereIncl]

lemma l2PairOneCLM_biharmonicSpin2H (s : ℕ) (u : SphereH (s + 4)) :
    l2PairOneCLM s (biharmonicSpin2H s u) = 0 := by
  unfold biharmonicSpin2H
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    map_smul, map_add, map_sub, smul_eq_mul, l2PairOneCLM_oneSubSphereLap]
  have h1 := congrFun (congrArg DFunLike.coe (l2PairOneCLM_comp_incl (s + 4) (s + 2) (by omega))) u
  have h2 := congrFun (congrArg DFunLike.coe (l2PairOneCLM_comp_incl (s + 4) s (by omega))) u
  dsimp at h1 h2
  linarith

lemma l2PairOmega2CLM_biharmonicSpin2H (s : ℕ) (u : SphereH (s + 4)) :
    l2PairOmega2CLM s (biharmonicSpin2H s u) = 0 := by
  unfold biharmonicSpin2H
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    map_smul, map_add, map_sub, smul_eq_mul, l2PairOmega2CLM_oneSubSphereLap]
  have h1 := congrFun (congrArg DFunLike.coe (l2PairOmega2CLM_comp_incl (s + 4) (s + 2) (by omega))) u
  have h2 := congrFun (congrArg DFunLike.coe (l2PairOmega2CLM_comp_incl (s + 4) s (by omega))) u
  dsimp at h1 h2
  linarith

/-- Restricted spin-2 biharmonic operator
`(1/2) Δ_γ (Δ_γ + 2) : SphereEvenL2H (s + 4) →L[ℝ] SphereEvenL2H s`. -/
def biharmonicSpin2L2CLM (s : ℕ) :
    SphereEvenL2H (s + 4) →L[ℝ] SphereEvenL2H s :=
  (((restrictSphereEvenCLM (biharmonicSpin2H s) (halfTurnCLM_biharmonicSpin2H s)).comp
    (SphereEvenL2Submodule (s + 4)).subtypeL)).codRestrict
    (SphereEvenL2Submodule s) fun u => by
      rw [mem_sphereEvenL2Submodule_iff]
      exact ⟨l2PairOneCLM_biharmonicSpin2H s u.1.1, l2PairOmega2CLM_biharmonicSpin2H s u.1.1⟩

lemma evalChartH_halfTurnCLM {s : ℕ} (hs : 2 ≤ s) (u : SphereH s)
    (b : Bool) {p : Pt2} (hp : p ∈ openBox2) :
    evalChartH s hs (halfTurnCLM s u) b p = evalChartH s hs u b (halfTurn2 p) := by
  have hp_box := openBox2_subset_box2 hp
  have hht_open : halfTurn2 p ∈ openBox2 := by
    rcases p with ⟨x, y⟩
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hp
    exact ⟨⟨by dsimp [halfTurn2]; linarith, by dsimp [halfTurn2]; linarith⟩,
           ⟨by dsimp [halfTurn2]; linarith, by dsimp [halfTurn2]; linarith⟩⟩
  have hht_box := openBox2_subset_box2 hht_open
  rw [evalChartH_eq_box s hs _ b hp_box, evalChartH_eq_box s hs u b hht_box]
  refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
    (L₁ := (evalIterPDerivCLM s [] hs b p hp_box).comp (halfTurnCLM s))
    (L₂ := evalIterPDerivCLM s [] hs b (halfTurn2 p) hht_box) fun f => ?_)) u
  simp [iterPDeriv]

lemma ker_biharmonicSpin2L2CLM (s : ℕ) (u : SphereEvenL2H (s + 4))
    (hu : biharmonicSpin2L2CLM s u = 0) : u = 0 := by
  have hbh_s : biharmonicSpin2H s u.1.1 = 0 := by
    have h1 := congrArg (fun x : SphereEvenL2H s => x.1.1) hu
    simpa [biharmonicSpin2L2CLM] using h1
  let w4 : SphereH 4 := sphereIncl (s + 4) 4 (by omega) u.1.1
  have hbh_4 : biharmonicSpin2H 0 w4 = 0 := by
    have hc := congrFun (congrArg DFunLike.coe (biharmonicSpin2H_comp_incl s 0 (Nat.zero_le s))) u.1.1
    dsimp [w4] at hc ⊢
    rw [hc, hbh_s, map_zero]
  have hsq_4 :
      oneSubSphereLapCLM 0 (oneSubSphereLapCLM 2 w4) =
        (4 : ℝ) • oneSubSphereLapCLM 0 (sphereIncl 4 2 (by omega) w4) -
          (3 : ℝ) • sphereIncl 4 0 (by omega) w4 := by
    have h1 : (2 : ℝ) • biharmonicSpin2H 0 w4 = 0 := by rw [hbh_4, smul_zero]
    unfold biharmonicSpin2H at h1
    simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
      smul_smul] at h1
    have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h2, one_smul] at h1
    exact eq_of_sub_eq_zero (by rw [← h1]; abel)
  let rhs2 : SphereH 2 :=
    (4 : ℝ) • oneSubSphereLapCLM 2 w4 - (3 : ℝ) • sphereIncl 4 2 (by omega) w4
  let w6 : SphereH 6 := (oneSubSphereLapEquiv 4).symm ((oneSubSphereLapEquiv 2).symm rhs2)
  have hw6_incl : sphereIncl 6 4 (by omega) w6 = w4 := by
    apply (oneSubSphereLapEquiv 2).injective
    apply (oneSubSphereLapEquiv 0).injective
    simp only [oneSubSphereLapEquiv_apply]
    have hc1 := congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl 4 2 (by omega))) w6
    have hc2 := congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl 2 0 (by omega)))
      (oneSubSphereLapCLM 4 w6)
    dsimp at hc1 hc2
    rw [hc1, hc2, ← oneSubSphereLapEquiv_apply 4 w6, (oneSubSphereLapEquiv 4).apply_symm_apply,
        ← oneSubSphereLapEquiv_apply 2 _, (oneSubSphereLapEquiv 2).apply_symm_apply]
    dsimp [rhs2]
    rw [map_sub, map_smul, map_smul, hsq_4]
    have hc3 := congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl 2 0 (by omega))) w4
    dsimp at hc3
    rw [hc3, ← ContinuousLinearMap.comp_apply (sphereIncl 2 0 _) (sphereIncl 4 2 _),
        sphereIncl_comp]
  have hw6_even : halfTurnCLM 6 w6 = w6 := by
    have hu_even : halfTurnCLM (s + 4) u.1.1 = u.1.1 :=
      (mem_sphereEvenSubmodule_iff (s + 4) u.1.1).mp u.1.2
    have hw4_even : halfTurnCLM 4 w4 = w4 := by
      dsimp [w4]; rw [halfTurnCLM_sphereIncl, hu_even]
    apply sphereIncl_injective 6 4 (by omega)
    rw [← halfTurnCLM_sphereIncl, hw6_incl, hw4_even]
  have hS_zero : ∀ a b : Fin 3, tracefreeHessLH a b 4 w6 = 0 := by
    have hen := inner_biharmonicSpin2H_zero w4
    rw [hbh_4, inner_zero_right] at hen
    intro a b
    have hsum0 : ∑ a' : Fin 3, ∑ b' : Fin 3,
        ‖tracefreeHessLH a' b' 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2 = 0 := hen.symm
    have ha_le : ∑ b' : Fin 3, ‖tracefreeHessLH a b' 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2 ≤ 0 := by
      rw [← hsum0]
      exact Finset.single_le_sum
        (f := fun i : Fin 3 => ∑ b' : Fin 3,
          ‖tracefreeHessLH i b' 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)
    have hab_sq : ‖tracefreeHessLH a b 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum
          (f := fun j : Fin 3 => ‖tracefreeHessLH a j 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ b)).trans ha_le)
        (sq_nonneg _)
    have hab0 : tracefreeHessLH a b 0 (sphereIncl 4 2 (by omega) w4) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hab_sq)
    apply sphereIncl_injective 4 0 (by omega)
    rw [map_zero]
    have hc := congrFun (congrArg DFunLike.coe (tracefreeHessLH_comp_incl a b 4 0 (by omega))) w6
    dsimp at hc
    rw [← hc, ← sphereIncl_comp 6 4 2 (by omega) (by omega), ContinuousLinearMap.comp_apply,
        hw6_incl, hab0]
  let F : Bool → Pt2 → ℝ := evalChartH 6 (by omega) w6
  have hF_cd4 : ∀ c : Bool, ContDiffOn ℝ (4 : WithTop ℕ∞) (F c) openBox2 :=
    fun c => contDiffOn_evalChartH_openBox2 (k := 4) (s := 6) (by omega) w6 c
  have hF_cd2 : ∀ c : Bool, ContDiffOn ℝ (2 : WithTop ℕ∞) (F c) openBox2 :=
    fun c => (hF_cd4 c).of_le (by norm_num)
  have hplanar0 : ∀ (c : Bool), ∀ p ∈ openBox2,
      planarHess1 (F c) p = 0 ∧ planarHess2 (F c) p = 0 := by
    intro c p hp
    have hopen := isOpen_openBox2
    have hg1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ (F c)) openBox2 := fun q hq => by
      have hcd2 := (hF_cd2 c).contDiffAt (hopen.mem_nhds hq)
      exact (hcd2.fderiv_right (m := (1 : ℕ)) (by norm_num)).contDiffWithinAt
    have hdx : DifferentiableAt ℝ (pderivX (F c)) p := by
      have hpx : pderivX (F c) = fun q => fderiv ℝ (F c) q (1, 0) := rfl
      rw [hpx]
      exact ((hg1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have hdy : DifferentiableAt ℝ (pderivY (F c)) p := by
      have hpy : pderivY (F c) = fun q => fderiv ℝ (F c) q (0, 1) := rfl
      rw [hpy]
      exact ((hg1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have hsym := pderivY_pderivX_eq_of_contDiffOn (hF_cd2 c) hp
    have hSc0 : ∀ a b : Fin 3, tracefreeHessChart c a b (F c) p = 0 := fun a b => by
      rw [← evalChartH_tracefreeHessLH_openBox2 a b w6 c hp, hS_zero a b]
      have h0 : (0 : SphereH 4) = smoothToSphereH 4 0 := (smoothToSphereH_zero 4).symm
      rw [h0, evalChartH_smooth]; rfl
    have hsq := (sum_tracefreeHessChart_sq_eq c hdx hdy hsym).1
    simp only [hSc0, sq, mul_zero, Finset.sum_const_zero] at hsq
    have hp_pos : 0 < (1 + normSq2 p) * (1 + normSq2 p) :=
      mul_pos (one_add_normSq2_pos p) (one_add_normSq2_pos p)
    have hsum_AB : planarHess1 (F c) p * planarHess1 (F c) p +
        planarHess2 (F c) p * planarHess2 (F c) p = 0 := by
      nlinarith
    exact ⟨by nlinarith [mul_self_nonneg (planarHess1 (F c) p),
                         mul_self_nonneg (planarHess2 (F c) p)],
           by nlinarith [mul_self_nonneg (planarHess1 (F c) p),
                         mul_self_nonneg (planarHess2 (F c) p)]⟩
  have hF_even : ∀ (c : Bool), ∀ p ∈ openBox2, F c (halfTurn2 p) = F c p := fun c p hp => by
    dsimp only [F]
    rw [← evalChartH_halfTurnCLM (by omega : 2 ≤ 6) w6 c hp, hw6_even]
  have hF_form : ∀ (c : Bool), ∃ α β : ℝ, ∀ p ∈ openBox2,
      F c p = (α + β * normSq2 p) / (1 + normSq2 p) := by
    intro c
    let ft : Pt2 → ℝ := fun q => (1 + normSq2 q) * F c q
    have hnorm_cd : ContDiffOn ℝ (3 : WithTop ℕ∞) (fun q : Pt2 => 1 + normSq2 q) openBox2 :=
      contDiffOn_const.add ((contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2))
    have hft_cd3 : ContDiffOn ℝ (3 : WithTop ℕ∞) ft openBox2 :=
      hnorm_cd.mul ((hF_cd4 c).of_le (by norm_num))
    have hquad := quadratic_on_openBox2_of_hess_zero hft_cd3
      (fun q hq => by
        rw [(weighted_planar_hess_identities (hF_cd2 c) hq).1, (hplanar0 c q hq).1, mul_zero])
      (fun q hq => by
        rw [(weighted_planar_hess_identities (hF_cd2 c) hq).2, (hplanar0 c q hq).2])
    have hp10 : ((1 : ℝ), (0 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hpm10 : ((-1 : ℝ), (0 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hp01 : ((0 : ℝ), (1 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hpm01 : ((0 : ℝ), (-1 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hev10 : ft (-1, 0) = ft (1, 0) := by
      have h := hF_even c (1, 0) hp10
      have hht : halfTurn2 (1, 0) = (-1, 0) := by ext <;> simp [halfTurn2]
      rw [hht] at h
      dsimp [ft, normSq2]; rw [h]; ring
    have hev01 : ft (0, -1) = ft (0, 1) := by
      have h := hF_even c (0, 1) hp01
      have hht : halfTurn2 (0, 1) = (0, -1) := by ext <;> simp [halfTurn2]
      rw [hht] at h
      dsimp [ft, normSq2]; rw [h]; ring
    have ha1_0 : pderivX ft (0, 0) = 0 := by
      have q1 := hquad (1, 0) hp10
      have q2 := hquad (-1, 0) hpm10
      dsimp [normSq2] at q1 q2
      linarith
    have ha2_0 : pderivY ft (0, 0) = 0 := by
      have q1 := hquad (0, 1) hp01
      have q2 := hquad (0, -1) hpm01
      dsimp [normSq2] at q1 q2
      linarith
    refine ⟨ft (0, 0), (1 / 2 : ℝ) * pderivX (pderivX ft) (0, 0), fun p hp => ?_⟩
    have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    rw [eq_div_iff hd, mul_comm, ← show ft p = (1 + normSq2 p) * F c p from rfl, hquad p hp,
        ha1_0, ha2_0]
    ring
  obtain ⟨α_t, β_t, hFt⟩ := hF_form true
  obtain ⟨α_f, β_f, hFf⟩ := hF_form false
  have hmatch : α_f = β_t ∧ β_f = α_t := by
    have hp10 : ((1 : ℝ), (0 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hp11 : ((1 : ℝ), (1 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have htr10 := evalChartH_transition 6 (by omega) w6 (p := (1, 0))
      (by simp [normSq2]; norm_num) (by norm_num [normSq2])
    have htr11 := evalChartH_transition 6 (by omega) w6 (p := (1, 1))
      (by simp [normSq2]; norm_num) (by simp [normSq2]; norm_num)
    have hst10 : stereoTransition2 (1, 0) = (1, 0) := by ext <;> simp [stereoTransition2, normSq2]
    have hst11 : stereoTransition2 (1, 1) = (1 / 2, 1 / 2) := by
      ext <;> (simp [stereoTransition2, normSq2]; norm_num)
    have hp_half : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openBox2 :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    rw [hst10] at htr10
    rw [hst11] at htr11
    change F false (1, 0) = F true (1, 0) at htr10
    change F false (1 / 2, 1 / 2) = F true (1, 1) at htr11
    rw [hFf (1, 0) hp10, hFt (1, 0) hp10] at htr10
    rw [hFf (1 / 2, 1 / 2) hp_half, hFt (1, 1) hp11] at htr11
    dsimp [normSq2] at htr10 htr11
    norm_num at htr10 htr11
    exact ⟨by linarith, by linarith⟩
  let c0 : ℝ := (α_t + β_t) / 2
  let c2 : ℝ := (α_t - β_t) / 2
  have hw6_span : w6 = c0 • smoothToSphereH 6 1 +
      c2 • smoothToSphereH 6 (SmoothSphereFn.sphereOmega 2) := by
    apply sub_eq_zero.mp
    refine eq_zero_of_evalChartH_eq_zero (by omega : 2 ≤ 6) fun b p hp2 => ?_
    have hp_open : p ∈ openBox2 :=
      stereoDisk2_four_subset_openBox2 (by change normSq2 p < 4; linarith)
    have hp_box := openBox2_subset_box2 hp_open
    rw [evalChartH_eq_box 6 (by omega) _ b hp_box, map_sub, map_add, map_smul, map_smul,
        ← evalChartH_eq_box 6 (by omega) w6 b hp_box,
        ← evalChartH_eq_box 6 (by omega) (smoothToSphereH 6 1) b hp_box,
        ← evalChartH_eq_box 6 (by omega) (smoothToSphereH 6 _) b hp_box,
        evalChartH_smooth, evalChartH_smooth]
    change F b p - (c0 * 1 + c2 * (SmoothSphereFn.sphereOmega 2).chart b p) = 0
    have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    cases b
    · rw [hFf p hp_open, hmatch.1, hmatch.2]
      dsimp [c0, c2, SmoothSphereFn.sphereOmega, poleSign]
      field_simp [hd]; ring
    · rw [hFt p hp_open]
      dsimp [c0, c2, SmoothSphereFn.sphereOmega, poleSign]
      field_simp [hd]; ring
  have hw4_span : w4 = c0 • smoothToSphereH 4 1 +
      c2 • smoothToSphereH 4 (SmoothSphereFn.sphereOmega 2) := by
    rw [← hw6_incl, hw6_span, map_add, map_smul, map_smul, sphereIncl_smooth, sphereIncl_smooth]
  obtain ⟨hu_p1, hu_p2⟩ := (mem_sphereEvenL2Submodule_iff (s + 4) u.1).mp u.2
  have hc0_zero : c0 = 0 := by
    have hp1 : l2PairOneCLM 4 w4 = 0 := by
      dsimp [w4]
      have hi := congrFun (congrArg DFunLike.coe
        (l2PairOneCLM_comp_incl (s + 4) 4 (by omega))) u.1.1
      dsimp at hi; rw [hi]; exact hu_p1
    rw [hw4_span, map_add, map_smul, map_smul, l2PairOneCLM_smooth, l2PairOneCLM_smooth,
        sphereIntegral_omega2_eq_zero, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hp1
    exact (mul_eq_zero.mp hp1).resolve_right (ne_of_gt sphereIntegral_one_pos)
  have hc2_zero : c2 = 0 := by
    have hp2 : l2PairOmega2CLM 4 w4 = 0 := by
      dsimp [w4]
      have hi := congrFun (congrArg DFunLike.coe
        (l2PairOmega2CLM_comp_incl (s + 4) 4 (by omega))) u.1.1
      dsimp at hi; rw [hi]; exact hu_p2
    rw [hw4_span, map_add, map_smul, map_smul, l2PairOmega2CLM_smooth, l2PairOmega2CLM_smooth,
        mul_one, sphereIntegral_omega2_eq_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hp2
    exact (mul_eq_zero.mp hp2).resolve_right (ne_of_gt sphereIntegral_omega2_sq_pos)
  rw [hc0_zero, hc2_zero, zero_smul, zero_smul, add_zero] at hw4_span
  exact Subtype.ext (Subtype.ext (sphereIncl_injective (s + 4) 4 (by omega)
    (by simpa [w4] using hw4_span)))

/-- **Spin-2 Biharmonic Isomorphism on `SphereEvenL2H`**:
`(1/2) Δ_γ (Δ_γ + 2) : SphereEvenL2H (s + 4) ≃L[ℝ] SphereEvenL2H s` is a topological linear
isomorphism for every `s ∈ ℕ`. -/
def biharmonicSpin2L2Equiv (s : ℕ) :
    SphereEvenL2H (s + 4) ≃L[ℝ] SphereEvenL2H s :=
  let L0 : SphereEvenL2H (s + 4) ≃L[ℝ] SphereEvenL2H s :=
    smulContinuousLinearEquiv (1 / 2 : ℝ) (by norm_num) (oneSubLapL2SqEquiv s)
  let K : SphereEvenL2H (s + 4) →L[ℝ] SphereEvenL2H s :=
    (-2 : ℝ) • ((sphereEvenL2Incl (s + 2) s (by omega)).comp
      (oneSubSphereLapL2Equiv (s + 2)).toContinuousLinearMap) +
    (3 / 2 : ℝ) • sphereEvenL2Incl (s + 4) s (by omega)
  have hdecomp : biharmonicSpin2L2CLM s = L0.toContinuousLinearMap + K := by
    ext u
    change biharmonicSpin2H s u.1.1 =
      (1 / 2 : ℝ) • oneSubSphereLapCLM s (oneSubSphereLapCLM (s + 2) u.1.1) +
        ((-2 : ℝ) • sphereIncl (s + 2) s (by omega) (oneSubSphereLapCLM (s + 2) u.1.1) +
         (3 / 2 : ℝ) • sphereIncl (s + 4) s (by omega) u.1.1)
    unfold biharmonicSpin2H
    simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply]
    have hc := congrFun (congrArg DFunLike.coe
      (oneSubSphereLapCLM_comp_incl (s + 2) s (by omega))) u.1.1
    dsimp at hc
    rw [hc]
    module
  have hK_cpt : IsCompactOperator K := by
    dsimp [K]
    exact (((isCompactOperator_sphereEvenL2Incl (by omega : s < s + 2)).comp_clm
      (oneSubSphereLapL2Equiv (s + 2)).toContinuousLinearMap).smul (-2 : ℝ)).add
      ((isCompactOperator_sphereEvenL2Incl (by omega : s < s + 4)).smul (3 / 2 : ℝ))
  continuousLinearEquivOfCompactPerturbation L0 hdecomp hK_cpt (ker_biharmonicSpin2L2CLM s)

@[simp] lemma biharmonicSpin2L2Equiv_apply (s : ℕ) (u : SphereEvenL2H (s + 4)) :
    biharmonicSpin2L2Equiv s u = biharmonicSpin2L2CLM s u := rfl

/-- Element `ω₂ ∈ SphereEvenMeanZeroH s`. -/
def omega2EvenMeanZeroH (s : ℕ) : SphereEvenMeanZeroH s :=
  ⟨omega2EvenH s, by
    rw [mem_sphereEvenMeanZeroSubmodule_iff, coe_omega2EvenH, l2PairOneCLM_smooth,
        sphereIntegral_omega2_eq_zero]⟩

/-- Inclusion `SphereEvenL2H s →L[ℝ] SphereEvenMeanZeroH s`. -/
def inclEvenL2ToMeanZeroCLM (s : ℕ) : SphereEvenL2H s →L[ℝ] SphereEvenMeanZeroH s :=
  ((SphereEvenL2Submodule s).subtypeL).codRestrict (SphereEvenMeanZeroSubmodule s) fun u =>
    ((mem_sphereEvenL2Submodule_iff s u.1).mp u.2).1

/-- Orthogonal `ℓ = 1 ⊕ (ℓ ≥ 2)` decomposition
`SphereEvenMeanZeroH s ≃L[ℝ] (ℝ × SphereEvenL2H s)` via `u ↦ (⟨ω₂, u⟩_{L²}, u_{ℓ ≥ 2})`. -/
def sphereEvenMeanZeroDecompEquiv (s : ℕ) :
    SphereEvenMeanZeroH s ≃L[ℝ] (ℝ × SphereEvenL2H s) :=
  let V2 : ℝ := sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2))
  let pair2 : SphereEvenMeanZeroH s →L[ℝ] ℝ :=
    (l2PairOmega2EvenCLM s).comp (SphereEvenMeanZeroSubmodule s).subtypeL
  let proj2 : SphereEvenMeanZeroH s →L[ℝ] SphereEvenL2H s :=
    (retractEvenL2CLM s).comp (SphereEvenMeanZeroSubmodule s).subtypeL
  let fwd : SphereEvenMeanZeroH s →L[ℝ] (ℝ × SphereEvenL2H s) := pair2.prod proj2
  let inv : (ℝ × SphereEvenL2H s) →L[ℝ] SphereEvenMeanZeroH s :=
    (V2⁻¹ • ContinuousLinearMap.fst ℝ ℝ (SphereEvenL2H s)).smulRight (omega2EvenMeanZeroH s) +
      (inclEvenL2ToMeanZeroCLM s).comp (ContinuousLinearMap.snd ℝ ℝ (SphereEvenL2H s))
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun u => by
      have hu1 : l2PairOneCLM s u.1.1 = 0 := u.2
      apply Subtype.ext; apply Subtype.ext
      change (V2⁻¹ * l2PairOmega2CLM s u.1.1) •
          smoothToSphereH s (SmoothSphereFn.sphereOmega 2) +
          (projEvenL2CLM s u.1).1 = u.1.1
      rw [coe_projEvenL2CLM_apply, hu1, mul_zero, zero_smul, sub_zero]
      dsimp [V2]
      abel)
    (fun ⟨c, v⟩ => by
      have hV2 : V2 ≠ 0 := ne_of_gt sphereIntegral_omega2_sq_pos
      obtain ⟨_, hv2⟩ := (mem_sphereEvenL2Submodule_iff s v.1).mp v.2
      refine Prod.ext ?_ ?_
      · change l2PairOmega2CLM s
          ((V2⁻¹ * c) • smoothToSphereH s (SmoothSphereFn.sphereOmega 2) + v.1.1) = c
        rw [map_add, map_smul, l2PairOmega2CLM_smooth, hv2, add_zero, smul_eq_mul]
        dsimp [V2] at hV2 ⊢
        rw [mul_assoc, mul_comm c V2, ← mul_assoc, inv_mul_cancel₀ hV2, one_mul]
      · apply Subtype.ext; apply Subtype.ext
        change (projEvenL2CLM s
          ((V2⁻¹ * c) • omega2EvenH s + v.1)).1 = v.1.1
        rw [map_add, map_smul, projEvenL2CLM_eq_self_of_mem v.2]
        have hw_zero : projEvenL2CLM s (omega2EvenH s) = 0 := by
          apply Subtype.ext
          rw [coe_projEvenL2CLM_apply, coe_omega2EvenH, l2PairOneCLM_smooth,
              l2PairOmega2CLM_smooth, sphereIntegral_omega2_eq_zero, mul_zero, zero_smul,
              sub_zero]
          dsimp [V2] at hV2
          rw [inv_mul_cancel₀ hV2, one_smul, sub_self]; rfl
        rw [hw_zero, smul_zero, zero_add])

/-- **Pre-Neck Full Torsion Controller Isomorphism (`preNeckTorsionEquiv`)**:
For any nonzero `ℓ = 1` electric/magnetic modulation gains `κ_el ≠ 0`, `κ_mag ≠ 0`, nonzero
`ℓ ≥ 2` shear integral gain `κ_shear ≠ 0`, and any bounded lower-triangular `ℓ = 1 → (ℓ ≥ 2)`
cross-coupling `B : (ℝ × ℝ) →L[ℝ] (SphereEvenL2H s × SphereEvenL2H s)`, the combined pre-neck
linearized torsion map
`((c_el, δj), (u_el, u_mag)) ↦ (div_γ(δP), curl_γ(δP))`
is a `ContinuousLinearEquiv`
`((ℝ × ℝ) × (SphereEvenL2H (s + 4) × SphereEvenL2H (s + 4))) ≃L[ℝ]
  (SphereEvenMeanZeroH s × SphereEvenMeanZeroH s)`. -/
def preNeckTorsionEquiv (s : ℕ)
    {κ_el κ_mag κ_shear : ℝ}
    (hκ_el : κ_el ≠ 0) (hκ_mag : κ_mag ≠ 0) (hκ_shear : κ_shear ≠ 0)
    (B : (ℝ × ℝ) →L[ℝ] (SphereEvenL2H s × SphereEvenL2H s)) :
    ((ℝ × ℝ) × (SphereEvenL2H (s + 4) × SphereEvenL2H (s + 4))) ≃L[ℝ]
      (SphereEvenMeanZeroH s × SphereEvenMeanZeroH s) :=
  let A_low : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (smulContinuousLinearEquiv κ_el hκ_el (ContinuousLinearEquiv.refl ℝ ℝ)).prodCongr
      (smulContinuousLinearEquiv κ_mag hκ_mag (ContinuousLinearEquiv.refl ℝ ℝ))
  let D_high : (SphereEvenL2H (s + 4) × SphereEvenL2H (s + 4)) ≃L[ℝ]
      (SphereEvenL2H s × SphereEvenL2H s) :=
    (smulContinuousLinearEquiv κ_shear hκ_shear (biharmonicSpin2L2Equiv s)).prodCongr
      (smulContinuousLinearEquiv κ_shear hκ_shear (biharmonicSpin2L2Equiv s))
  let E_block :
      ((ℝ × ℝ) × (SphereEvenL2H (s + 4) × SphereEvenL2H (s + 4))) ≃L[ℝ]
        ((ℝ × ℝ) × (SphereEvenL2H s × SphereEvenL2H s)) :=
    blockLowerTriangularEquiv A_low D_high B
  let E_reord :
      ((ℝ × ℝ) × (SphereEvenL2H s × SphereEvenL2H s)) ≃L[ℝ]
        ((ℝ × SphereEvenL2H s) × (ℝ × SphereEvenL2H s)) :=
    ContinuousLinearEquiv.equivOfInverse
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
       (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
      ((((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
       (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
  (E_block.trans E_reord).trans
    ((sphereEvenMeanZeroDecompEquiv s).symm.prodCongr (sphereEvenMeanZeroDecompEquiv s).symm)

/-! ### 5. Global Uniformization Diffeomorphism `Θ_b : S² → S²` (`|b| < 1`) and `thetaPullbackEquiv` -/

/-- Spin parameter ratio `c_b = b² / (1 + b²) ∈ [0, 1/2)` for `|b| < 1`. -/
def thetaSpinCoeff (b : ℝ) : ℝ :=
  b ^ 2 / (1 + b ^ 2)

lemma thetaSpinCoeff_nonneg (b : ℝ) : 0 ≤ thetaSpinCoeff b := by
  unfold thetaSpinCoeff; positivity

lemma thetaSpinCoeff_lt_half {b : ℝ} (hb : |b| < 1) : thetaSpinCoeff b < 1 / 2 := by
  unfold thetaSpinCoeff
  have hb_lt := abs_lt.mp hb
  have hb2 : b ^ 2 < 1 := by nlinarith [hb_lt.1, hb_lt.2]
  have hd : 0 < 1 + b ^ 2 := by positivity
  rw [div_lt_iff₀ hd]
  linarith

/-- Radial exponential scale `exp(c_b * (1 - u) / (1 + u))` of `Θ_b`. -/
def thetaExpFactor (b u : ℝ) : ℝ :=
  Real.exp (thetaSpinCoeff b * (1 - u) / (1 + u))

lemma thetaExpFactor_pos (b u : ℝ) : 0 < thetaExpFactor b u :=
  Real.exp_pos _

lemma thetaExpFactor_le_exp_half {b u : ℝ} (hb : |b| < 1) (hu : 0 ≤ u) :
    thetaExpFactor b u ≤ Real.exp (1 / 2) := by
  unfold thetaExpFactor
  apply Real.exp_le_exp.mpr
  have hc0 : 0 ≤ thetaSpinCoeff b := thetaSpinCoeff_nonneg b
  have hc : thetaSpinCoeff b < 1 / 2 := thetaSpinCoeff_lt_half hb
  have hd : 0 < 1 + u := by linarith
  have h1 : (1 - u) / (1 + u) ≤ 1 := by
    rw [div_le_iff₀ hd]; linarith
  calc thetaSpinCoeff b * (1 - u) / (1 + u)
      = thetaSpinCoeff b * ((1 - u) / (1 + u)) := mul_div_assoc _ _ _
    _ ≤ thetaSpinCoeff b * 1 := mul_le_mul_of_nonneg_left h1 hc0
    _ ≤ 1 / 2 := by linarith

/-- Squared-radius map `Ψ_b(u) = u * (thetaExpFactor b u)²` on `(-1/2, ∞)`. -/
def thetaRadialPsi (b u : ℝ) : ℝ :=
  u * (thetaExpFactor b u) ^ 2

lemma thetaRadialPsi_eq_exp (b u : ℝ) :
    thetaRadialPsi b u = u * Real.exp (2 * thetaSpinCoeff b * (1 - u) / (1 + u)) := by
  unfold thetaRadialPsi thetaExpFactor
  rw [sq, ← Real.exp_add]
  congr 2; ring

lemma contDiffOn_thetaRadialPsi (b : ℝ) {S : Set ℝ} (hS : ∀ u ∈ S, 1 + u ≠ 0) :
    ContDiffOn ℝ smoothOrder (thetaRadialPsi b) S := by
  have hfn : thetaRadialPsi b = fun u =>
      u * Real.exp (2 * thetaSpinCoeff b * (1 - u) / (1 + u)) :=
    funext (thetaRadialPsi_eq_exp b)
  rw [hfn]
  refine contDiffOn_id.mul (Real.contDiff_exp.comp_contDiffOn ?_)
  exact ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div
    (contDiffOn_const.add contDiffOn_id) hS)

/-- Explicit derivative of `thetaRadialPsi b` for `1 + u ≠ 0`. -/
def thetaRadialPsiDeriv (b u : ℝ) : ℝ :=
  Real.exp (2 * thetaSpinCoeff b * (1 - u) / (1 + u)) *
    ((1 + u) ^ 2 - 4 * thetaSpinCoeff b * u) / (1 + u) ^ 2

lemma hasDerivAt_thetaRadialPsi (b : ℝ) {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt (thetaRadialPsi b) (thetaRadialPsiDeriv b u) u := by
  have hfn : thetaRadialPsi b = fun x =>
      x * Real.exp ((2 * thetaSpinCoeff b) * ((1 - x) / (1 + x))) := by
    ext x; rw [thetaRadialPsi_eq_exp]; congr 2; ring
  rw [hfn]
  have hq : HasDerivAt (fun x : ℝ => (1 - x) / (1 + x)) (-2 / (1 + u) ^ 2) u := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
    convert h1.div h2 hu using 1
    ring
  have hexp : HasDerivAt
      (fun x : ℝ => Real.exp ((2 * thetaSpinCoeff b) * ((1 - x) / (1 + x))))
      (Real.exp ((2 * thetaSpinCoeff b) * ((1 - u) / (1 + u))) *
        ((2 * thetaSpinCoeff b) * (-2 / (1 + u) ^ 2))) u := by
    exact (hq.const_mul (2 * thetaSpinCoeff b)).exp
  refine ((hasDerivAt_id u).fun_mul hexp).congr_deriv ?_
  dsimp [thetaRadialPsiDeriv]
  have he : (2 * thetaSpinCoeff b) * ((1 - u) / (1 + u)) =
      2 * thetaSpinCoeff b * (1 - u) / (1 + u) := (mul_div_assoc _ _ _).symm
  rw [he]
  field_simp [hu]; ring

lemma thetaRadialPsiDeriv_pos {b u : ℝ} (hb : |b| < 1) (hu : -1 / 2 < u) :
    0 < thetaRadialPsiDeriv b u := by
  unfold thetaRadialPsiDeriv
  have hc0 : 0 ≤ thetaSpinCoeff b := thetaSpinCoeff_nonneg b
  have hc : thetaSpinCoeff b < 1 / 2 := thetaSpinCoeff_lt_half hb
  have h1u : 0 < 1 + u := by linarith
  have hnum : 0 < (1 + u) ^ 2 - 4 * thetaSpinCoeff b * u := by
    have hid : (1 + u) ^ 2 - 4 * thetaSpinCoeff b * u =
        (1 - 2 * thetaSpinCoeff b) * (1 + 2 * u) + 2 * thetaSpinCoeff b + u ^ 2 := by ring
    rw [hid]
    have hfac : 0 < (1 - 2 * thetaSpinCoeff b) * (1 + 2 * u) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg u]
  positivity

lemma strictMonoOn_thetaRadialPsi {b : ℝ} (hb : |b| < 1) :
    StrictMonoOn (thetaRadialPsi b) (Ioi (-1 / 2 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (-1 / 2 : ℝ)) ?_ fun u hu => ?_
  · exact (contDiffOn_thetaRadialPsi b fun x hx => by
      have : -1 / 2 < x := hx; linarith).continuousOn
  · rw [interior_Ioi] at hu
    have hlt : -1 / 2 < u := hu
    rw [(hasDerivAt_thetaRadialPsi b (by linarith)).deriv]
    exact thetaRadialPsiDeriv_pos hb hlt

lemma thetaRadialPsi_zero (b : ℝ) : thetaRadialPsi b 0 = 0 := by
  simp [thetaRadialPsi]

lemma thetaRadialPsi_neg_quarter_lt_zero (b : ℝ) :
    thetaRadialPsi b (-1 / 4) < 0 := by
  unfold thetaRadialPsi
  have hp : 0 < (thetaExpFactor b (-1 / 4)) ^ 2 := sq_pos_of_pos (thetaExpFactor_pos b _)
  nlinarith

lemma exists_thetaRadialPsi_eq {b w : ℝ} (_hb : |b| < 1)
    (hw : thetaRadialPsi b (-1 / 4) < w) :
    ∃ u : ℝ, -1 / 4 < u ∧ thetaRadialPsi b u = w := by
  let c_b := thetaSpinCoeff b
  have hc0 : 0 ≤ c_b := thetaSpinCoeff_nonneg b
  let u_hi : ℝ := max 0 w * Real.exp (2 * c_b) + 1
  have hu_hi_pos : 0 < u_hi := by positivity
  have hpsi_hi : w < thetaRadialPsi b u_hi := by
    rw [thetaRadialPsi_eq_exp]
    have hd : 0 < 1 + u_hi := by linarith
    have hge_neg1 : (-1 : ℝ) ≤ (1 - u_hi) / (1 + u_hi) := by
      rw [le_div_iff₀ hd]; linarith
    have hexp_ge : Real.exp (-2 * c_b) ≤
        Real.exp (2 * c_b * (1 - u_hi) / (1 + u_hi)) := by
      apply Real.exp_le_exp.mpr
      calc -2 * c_b = (2 * c_b) * (-1) := by ring
        _ ≤ (2 * c_b) * ((1 - u_hi) / (1 + u_hi)) :=
          mul_le_mul_of_nonneg_left hge_neg1 (by linarith)
        _ = 2 * c_b * (1 - u_hi) / (1 + u_hi) := (mul_div_assoc _ _ _).symm
    have hprod : w + Real.exp (-2 * c_b) ≤
        u_hi * Real.exp (2 * c_b * (1 - u_hi) / (1 + u_hi)) := by
      calc w + Real.exp (-2 * c_b)
          ≤ max 0 w + Real.exp (-2 * c_b) := by linarith [le_max_right 0 w]
        _ = (max 0 w * Real.exp (2 * c_b) + 1) * Real.exp (-2 * c_b) := by
            rw [add_mul, one_mul, mul_assoc, ← Real.exp_add]
            simp
        _ ≤ u_hi * Real.exp (2 * c_b * (1 - u_hi) / (1 + u_hi)) :=
            mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hu_hi_pos)
    linarith [Real.exp_pos (-2 * c_b)]
  have hle_ends : (-1 / 4 : ℝ) ≤ u_hi := by linarith
  have hcont_icc : ContinuousOn (thetaRadialPsi b) (Icc (-1 / 4 : ℝ) u_hi) :=
    (contDiffOn_thetaRadialPsi b fun x hx => by linarith [hx.1]).continuousOn
  have hw_mem : w ∈ Icc (thetaRadialPsi b (-1 / 4)) (thetaRadialPsi b u_hi) :=
    ⟨le_of_lt hw, le_of_lt hpsi_hi⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hle_ends hcont_icc hw_mem
  refine ⟨u, lt_of_le_of_ne hu_mem.1 ?_, hu_eq⟩
  intro heq
  rw [← heq] at hu_eq
  linarith

/-- Inverse `Ψ_b⁻¹(w)` of `thetaRadialPsi b` on `(Ψ_b(-1/4), ∞) ⊇ [0, ∞)` for `|b| < 1`. -/
def thetaRadialInv (b w : ℝ) : ℝ :=
  by
    classical
    exact if h : |b| < 1 ∧ thetaRadialPsi b (-1 / 4) < w then
      (exists_thetaRadialPsi_eq h.1 h.2).choose
    else 0

lemma thetaRadialInv_spec {b w : ℝ} (hb : |b| < 1)
    (hw : thetaRadialPsi b (-1 / 4) < w) :
    -1 / 4 < thetaRadialInv b w ∧ thetaRadialPsi b (thetaRadialInv b w) = w := by
  have h : |b| < 1 ∧ thetaRadialPsi b (-1 / 4) < w := ⟨hb, hw⟩
  unfold thetaRadialInv
  simp only [h, and_self, ↓reduceDIte]
  exact (exists_thetaRadialPsi_eq hb hw).choose_spec

lemma thetaRadialInv_apply_psi {b u : ℝ} (hb : |b| < 1) (hu : -1 / 4 < u) :
    thetaRadialInv b (thetaRadialPsi b u) = u := by
  have hmono := strictMonoOn_thetaRadialPsi hb
  have hw : thetaRadialPsi b (-1 / 4) < thetaRadialPsi b u :=
    hmono (by norm_num : (-1 / 2 : ℝ) < -1 / 4) (by linarith : (-1 / 2 : ℝ) < u) hu
  obtain ⟨hu', heq⟩ := thetaRadialInv_spec hb hw
  exact hmono.injOn (by linarith : (-1 / 2 : ℝ) < thetaRadialInv b (thetaRadialPsi b u))
    (by linarith : (-1 / 2 : ℝ) < u) heq

lemma thetaRadialInv_nonneg {b w : ℝ} (hb : |b| < 1) (hw : 0 ≤ w) :
    0 ≤ thetaRadialInv b w := by
  have hw' : thetaRadialPsi b (-1 / 4) < w :=
    lt_of_lt_of_le (thetaRadialPsi_neg_quarter_lt_zero b) hw
  obtain ⟨hu_gt, heq⟩ := thetaRadialInv_spec hb hw'
  by_contra hlt
  have hneg : thetaRadialInv b w < 0 := not_le.mp hlt
  have hpsi_lt : thetaRadialPsi b (thetaRadialInv b w) < thetaRadialPsi b 0 :=
    (strictMonoOn_thetaRadialPsi hb) (by linarith : (-1 / 2 : ℝ) < thetaRadialInv b w)
      (by norm_num : (-1 / 2 : ℝ) < 0) hneg
  rw [heq, thetaRadialPsi_zero] at hpsi_lt
  linarith

lemma contDiffOn_thetaRadialInv {b : ℝ} (hb : |b| < 1) :
    ContDiffOn ℝ smoothOrder (thetaRadialInv b) (Ioi (thetaRadialPsi b (-1 / 4))) := by
  have hopen_src : IsOpen (Ioi (-1 / 2 : ℝ)) := isOpen_Ioi
  have hopen_q : IsOpen (Ioi (-1 / 4 : ℝ)) := isOpen_Ioi
  have hopen_tgt : IsOpen (Ioi (thetaRadialPsi b (-1 / 4))) := isOpen_Ioi
  intro w₀ hw₀
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hu₀_q, hpsi_u₀⟩ := thetaRadialInv_spec hb hw₀
  let u₀ : ℝ := thetaRadialInv b w₀
  have hu₀_half : (-1 / 2 : ℝ) < u₀ := by dsimp [u₀]; linarith
  have hf_cd : ContDiffAt ℝ smoothOrder (thetaRadialPsi b) u₀ :=
    (contDiffOn_thetaRadialPsi b (S := Ioi (-1 / 2 : ℝ)) fun x hx => by
      have : -1 / 2 < x := hx; linarith).contDiffAt (hopen_src.mem_nhds hu₀_half)
  let d₀ : ℝ := thetaRadialPsiDeriv b u₀
  have hd₀_pos : 0 < d₀ := thetaRadialPsiDeriv_pos hb hu₀_half
  have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀_pos
  let f'_equiv : ℝ ≃L[ℝ] ℝ :=
    smulContinuousLinearEquiv d₀ hd₀_ne (ContinuousLinearEquiv.refl ℝ ℝ)
  have hf' : HasFDerivAt (thetaRadialPsi b) (f'_equiv : ℝ →L[ℝ] ℝ) u₀ := by
    have h1 := (hasDerivAt_thetaRadialPsi b (u := u₀) (by linarith)).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [f'_equiv, smulContinuousLinearEquiv, d₀, mul_comm]
  have hsm_ne : (smoothOrder : WithTop ℕ∞) ≠ 0 := by simp [smoothOrder]
  let e := hf_cd.toOpenPartialHomeomorph (thetaRadialPsi b) hf' hsm_ne
  have hu₀_esrc : u₀ ∈ e.source :=
    hf_cd.mem_toOpenPartialHomeomorph_source hf' hsm_ne
  have hw₀_etgt : thetaRadialPsi b u₀ ∈ e.target :=
    hf_cd.image_mem_toOpenPartialHomeomorph_target hf' hsm_ne
  have he_symm_u₀ : e.symm w₀ = u₀ := by
    have hpsi_eq : thetaRadialPsi b u₀ = w₀ := hpsi_u₀
    conv_lhs => rw [← hpsi_eq]
    exact e.left_inv hu₀_esrc
  have hloc_cd : ContDiffAt ℝ smoothOrder (hf_cd.localInverse hf' hsm_ne) w₀ := by
    have h1 := hf_cd.to_localInverse hf' hsm_ne
    dsimp [u₀] at h1
    rwa [hpsi_u₀] at h1
  refine hloc_cd.congr_of_eventuallyEq ?_
  have hetgt_nhds : e.target ∈ 𝓝 w₀ := by
    have hmem : w₀ ∈ e.target := by dsimp [u₀] at hw₀_etgt; rwa [hpsi_u₀] at hw₀_etgt
    exact e.open_target.mem_nhds hmem
  have hsymm_cont : ContinuousAt e.symm w₀ :=
    e.continuousOn_invFun.continuousAt hetgt_nhds
  have hpre_nhds : e.symm ⁻¹' Ioi (-1 / 4 : ℝ) ∈ 𝓝 w₀ :=
    hsymm_cont.preimage_mem_nhds (hopen_q.mem_nhds (by rw [he_symm_u₀]; exact hu₀_q))
  filter_upwards [hopen_tgt.mem_nhds hw₀, hetgt_nhds, hpre_nhds] with w hw_t hw_e hw_pre
  have hpsi_e : thetaRadialPsi b (e.symm w) = w := e.right_inv hw_e
  have he_gt : -1 / 4 < e.symm w := hw_pre
  have hinv_eq : thetaRadialInv b w = e.symm w := by
    conv_lhs => rw [← hpsi_e]
    exact thetaRadialInv_apply_psi hb he_gt
  exact hinv_eq

/-- Inverse radial scale `(thetaExpFactor b (thetaRadialInv b w))⁻¹` of `Θ_b⁻¹`. -/
def thetaInvScale (b w : ℝ) : ℝ :=
  (thetaExpFactor b (thetaRadialInv b w))⁻¹

lemma thetaInvScale_pos (b w : ℝ) : 0 < thetaInvScale b w :=
  inv_pos.mpr (thetaExpFactor_pos b _)

lemma contDiff_normSq2_smooth : ContDiff ℝ smoothOrder normSq2 :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

/-- Forward global uniformization map `Θ_b(X, Y) = exp(c_b (1 - r²)/(1 + r²)) (X, Y)` on `Pt2`. -/
def thetaFwd (b : ℝ) (p : Pt2) : Pt2 :=
  (thetaExpFactor b (normSq2 p) * p.1, thetaExpFactor b (normSq2 p) * p.2)

/-- Inverse global uniformization map `Θ_b⁻¹` on `Pt2`. -/
def thetaInv (b : ℝ) (q : Pt2) : Pt2 :=
  (thetaInvScale b (normSq2 q) * q.1, thetaInvScale b (normSq2 q) * q.2)

lemma contDiff_thetaFwd (b : ℝ) : ContDiff ℝ smoothOrder (thetaFwd b) := by
  have hexp : ContDiff ℝ smoothOrder (fun p : Pt2 => thetaExpFactor b (normSq2 p)) := by
    unfold thetaExpFactor
    exact Real.contDiff_exp.comp
      (((contDiff_const.mul (contDiff_const.sub contDiff_normSq2_smooth)).div
        (contDiff_const.add contDiff_normSq2_smooth)
        fun p => one_add_normSq2_ne_zero p))
  exact (hexp.mul contDiff_fst).prodMk (hexp.mul contDiff_snd)

lemma contDiff_thetaInv {b : ℝ} (hb : |b| < 1) : ContDiff ℝ smoothOrder (thetaInv b) := by
  let U : Set ℝ := Ioi (thetaRadialPsi b (-1 / 4))
  have hmaps : MapsTo normSq2 Set.univ U := fun q _ =>
    lt_of_lt_of_le (thetaRadialPsi_neg_quarter_lt_zero b) (normSq2_nonneg q)
  have hu_cd : ContDiff ℝ smoothOrder (fun q : Pt2 => thetaRadialInv b (normSq2 q)) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_thetaRadialInv hb).comp contDiff_normSq2_smooth.contDiffOn hmaps
  have h1u_ne : ∀ q : Pt2, 1 + thetaRadialInv b (normSq2 q) ≠ 0 := fun q => by
    have hnn := thetaRadialInv_nonneg hb (normSq2_nonneg q)
    linarith
  have hscale : ContDiff ℝ smoothOrder (fun q : Pt2 => thetaInvScale b (normSq2 q)) := by
    have hfn : (fun q : Pt2 => thetaInvScale b (normSq2 q)) = fun q =>
        Real.exp (-(thetaSpinCoeff b * (1 - thetaRadialInv b (normSq2 q)) /
          (1 + thetaRadialInv b (normSq2 q)))) := by
      ext q; unfold thetaInvScale thetaExpFactor; rw [Real.exp_neg]
    rw [hfn]
    exact Real.contDiff_exp.comp
      (((contDiff_const.mul (contDiff_const.sub hu_cd)).div
        (contDiff_const.add hu_cd) h1u_ne).neg)
  exact (hscale.mul contDiff_fst).prodMk (hscale.mul contDiff_snd)

lemma normSq2_thetaFwd (b : ℝ) (p : Pt2) :
    normSq2 (thetaFwd b p) = thetaRadialPsi b (normSq2 p) := by
  unfold thetaFwd thetaRadialPsi normSq2
  dsimp; ring

lemma normSq2_thetaInv {b : ℝ} (hb : |b| < 1) (q : Pt2) :
    normSq2 (thetaInv b q) = thetaRadialInv b (normSq2 q) := by
  have hw : thetaRadialPsi b (-1 / 4) < normSq2 q :=
    lt_of_lt_of_le (thetaRadialPsi_neg_quarter_lt_zero b) (normSq2_nonneg q)
  obtain ⟨_, hpsi⟩ := thetaRadialInv_spec hb hw
  set u := thetaRadialInv b (normSq2 q) with hu_def
  have hne : thetaExpFactor b u ≠ 0 := ne_of_gt (thetaExpFactor_pos b u)
  change normSq2 ((thetaExpFactor b u)⁻¹ * q.1, (thetaExpFactor b u)⁻¹ * q.2) = u
  have h1 : normSq2 ((thetaExpFactor b u)⁻¹ * q.1, (thetaExpFactor b u)⁻¹ * q.2) =
      (thetaExpFactor b u)⁻¹ ^ 2 * normSq2 q := by
    unfold normSq2; dsimp; ring
  have hpsi_u : normSq2 q = u * (thetaExpFactor b u) ^ 2 := hpsi.symm
  rw [h1, hpsi_u]
  field_simp [hne]

lemma thetaInv_thetaFwd {b : ℝ} (hb : |b| < 1) (p : Pt2) :
    thetaInv b (thetaFwd b p) = p := by
  have hu : -1 / 4 < normSq2 p := lt_of_lt_of_le (by norm_num) (normSq2_nonneg p)
  have hinv_u : thetaRadialInv b (normSq2 (thetaFwd b p)) = normSq2 p := by
    rw [normSq2_thetaFwd]; exact thetaRadialInv_apply_psi hb hu
  have hne : thetaExpFactor b (normSq2 p) ≠ 0 := ne_of_gt (thetaExpFactor_pos b _)
  unfold thetaInv thetaInvScale
  rw [hinv_u]
  unfold thetaFwd
  ext <;> dsimp <;> field_simp [hne]

lemma thetaFwd_thetaInv {b : ℝ} (hb : |b| < 1) (q : Pt2) :
    thetaFwd b (thetaInv b q) = q := by
  have hnorm := normSq2_thetaInv hb q
  have hne : thetaExpFactor b (thetaRadialInv b (normSq2 q)) ≠ 0 :=
    ne_of_gt (thetaExpFactor_pos b _)
  unfold thetaFwd
  rw [hnorm]
  dsimp [thetaInv, thetaInvScale]
  ext <;> dsimp <;> field_simp [hne]

lemma thetaFwd_halfTurn2 (b : ℝ) (p : Pt2) :
    thetaFwd b (halfTurn2 p) = halfTurn2 (thetaFwd b p) := by
  have hn : normSq2 (halfTurn2 p) = normSq2 p := by
    unfold halfTurn2 normSq2; dsimp; ring
  unfold thetaFwd
  rw [hn]
  unfold halfTurn2
  ext <;> dsimp <;> ring

lemma thetaInv_halfTurn2 {b : ℝ} (hb : |b| < 1) (q : Pt2) :
    thetaInv b (halfTurn2 q) = halfTurn2 (thetaInv b q) := by
  apply (Equiv.ofBijective (thetaFwd b)
    ⟨fun x y h => by rw [← thetaInv_thetaFwd hb x, h, thetaInv_thetaFwd hb y],
     fun y => ⟨thetaInv b y, thetaFwd_thetaInv hb y⟩⟩).injective
  change thetaFwd b (thetaInv b (halfTurn2 q)) = thetaFwd b (halfTurn2 (thetaInv b q))
  rw [thetaFwd_thetaInv hb, thetaFwd_halfTurn2, thetaFwd_thetaInv hb]

lemma thetaFwd_stereoTransition2 (b : ℝ) {p : Pt2} (hp : normSq2 p ≠ 0) :
    thetaFwd b (stereoTransition2 p) = stereoTransition2 (thetaFwd b p) := by
  have he_ne : thetaExpFactor b (normSq2 p) ≠ 0 := ne_of_gt (thetaExpFactor_pos b _)
  have hexp_inv : thetaExpFactor b (normSq2 (stereoTransition2 p)) =
      (thetaExpFactor b (normSq2 p))⁻¹ := by
    rw [normSq2_stereoTransition2 hp]
    unfold thetaExpFactor
    rw [← Real.exp_neg]
    congr 1
    have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    have h2 : 1 + 1 / normSq2 p ≠ 0 := by
      have hp_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
      positivity
    rw [div_eq_iff h2]
    apply eq_of_sub_eq_zero
    field_simp [hp, h1]
    ring
  have hnorm_th : normSq2 (thetaFwd b p) = (thetaExpFactor b (normSq2 p)) ^ 2 * normSq2 p := by
    unfold thetaFwd normSq2; dsimp; ring
  have h1 : thetaFwd b (stereoTransition2 p) =
      ((thetaExpFactor b (normSq2 p))⁻¹ * (p.1 / normSq2 p),
       (thetaExpFactor b (normSq2 p))⁻¹ * (p.2 / normSq2 p)) := by
    unfold thetaFwd
    rw [hexp_inv]
    rfl
  have h2 : stereoTransition2 (thetaFwd b p) =
      ((thetaExpFactor b (normSq2 p) * p.1) / ((thetaExpFactor b (normSq2 p)) ^ 2 * normSq2 p),
       (thetaExpFactor b (normSq2 p) * p.2) / ((thetaExpFactor b (normSq2 p)) ^ 2 * normSq2 p)) := by
    unfold stereoTransition2
    rw [hnorm_th]
    rfl
  rw [h1, h2]
  ext <;> dsimp <;> field_simp [hp, he_ne]

lemma thetaInv_stereoTransition2 {b : ℝ} (hb : |b| < 1) {q : Pt2} (hq : normSq2 q ≠ 0) :
    thetaInv b (stereoTransition2 q) = stereoTransition2 (thetaInv b q) := by
  have hne_inv : normSq2 (thetaInv b q) ≠ 0 := by
    intro h0
    have h1 : thetaFwd b (thetaInv b q) = thetaFwd b (0, 0) := by
      have hq0 : thetaInv b q = (0, 0) := by
        rcases hpair : thetaInv b q with ⟨x, y⟩
        rw [hpair] at h0
        unfold normSq2 at h0; dsimp at h0
        ext <;> dsimp <;> nlinarith [sq_nonneg x, sq_nonneg y]
      rw [hq0]
    rw [thetaFwd_thetaInv hb] at h1
    have hq_zero : normSq2 q = 0 := by
      rw [h1]; simp [thetaFwd, normSq2]
    exact hq hq_zero
  apply (Function.LeftInverse.injective (thetaInv_thetaFwd hb))
  rw [thetaFwd_thetaInv hb, thetaFwd_stereoTransition2 b hne_inv, thetaFwd_thetaInv hb]

private lemma exp_one_lt_three_aux : Real.exp 1 < 3 := by
  have h16 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    have h := Real.add_one_le_exp (-1 / 6 : ℝ)
    linarith
  have hle : Real.exp (1 / 6) ≤ 6 / 5 := by
    have hmul := mul_le_mul_of_nonneg_right h16 (le_of_lt (Real.exp_pos (1 / 6)))
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have hpow : (Real.exp (1 / 6)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 6
  have hexp1 : (Real.exp (1 / 6)) ^ 6 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp1] at hpow
  linarith [show ((6 / 5 : ℝ) ^ 6) < 3 by norm_num]

lemma thetaFwd_maps_disk3_to_box3 {b : ℝ} (hb : |b| < 1) {p : Pt2} (hp : normSq2 p < 3) :
    thetaFwd b p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := by
  have hexp_lt3 : Real.exp 1 < 3 := exp_one_lt_three_aux
  have he_le : (thetaExpFactor b (normSq2 p)) ^ 2 ≤ Real.exp 1 := by
    have h1 := thetaExpFactor_le_exp_half hb (normSq2_nonneg p)
    calc (thetaExpFactor b (normSq2 p)) ^ 2
        ≤ (Real.exp (1 / 2)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (thetaExpFactor_pos b _)) h1 2
      _ = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hnorm_lt9 : normSq2 (thetaFwd b p) < 9 := by
    rw [normSq2_thetaFwd]
    unfold thetaRadialPsi
    nlinarith [normSq2_nonneg p, sq_nonneg (thetaExpFactor b (normSq2 p))]
  rcases hpair : thetaFwd b p with ⟨x, y⟩
  rw [hpair] at hnorm_lt9
  unfold normSq2 at hnorm_lt9
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]

lemma thetaInv_maps_disk3_to_box3 {b : ℝ} (hb : |b| < 1) {q : Pt2} (hq : normSq2 q < 3) :
    thetaInv b q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := by
  have hexp_lt3 : Real.exp 1 < 3 := exp_one_lt_three_aux
  let u := thetaRadialInv b (normSq2 q)
  have hu_nn : 0 ≤ u := thetaRadialInv_nonneg hb (normSq2_nonneg q)
  have hpsi_u : thetaRadialPsi b u = normSq2 q :=
    (thetaRadialInv_spec hb
      (lt_of_lt_of_le (thetaRadialPsi_neg_quarter_lt_zero b) (normSq2_nonneg q))).2
  have hexp_ge : Real.exp (-1) ≤ Real.exp (2 * thetaSpinCoeff b * (1 - u) / (1 + u)) := by
    apply Real.exp_le_exp.mpr
    have hc : thetaSpinCoeff b < 1 / 2 := thetaSpinCoeff_lt_half hb
    have hc0 : 0 ≤ thetaSpinCoeff b := thetaSpinCoeff_nonneg b
    have hd : 0 < 1 + u := by linarith
    rw [le_div_iff₀ hd]
    nlinarith
  have hu_lt9 : u < 9 := by
    rw [thetaRadialPsi_eq_exp] at hpsi_u
    have h1 : u * Real.exp (-1) ≤ normSq2 q := by
      rw [← hpsi_u]
      exact mul_le_mul_of_nonneg_left hexp_ge hu_nn
    have h2 : u ≤ normSq2 q * Real.exp 1 := by
      calc u = (u * Real.exp (-1)) * Real.exp 1 := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ normSq2 q * Real.exp 1 :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos 1))
    nlinarith [normSq2_nonneg q]
  have hn_inv : normSq2 (thetaInv b q) < 9 := by
    rw [normSq2_thetaInv hb q]; exact hu_lt9
  rcases hpair : thetaInv b q with ⟨x, y⟩
  rw [hpair] at hn_inv
  unfold normSq2 at hn_inv
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- Precomposition of `f : SmoothSphereFn` with a global `stereoTransition2`-commuting `C^∞` map
`Θ : Pt2 → Pt2` preserving nonvanishing `normSq2`. -/
def SmoothSphereFn.compStereoMap (Θ : Pt2 → Pt2) (hΘ : ContDiff ℝ smoothOrder Θ)
    (hΘ_ne : ∀ {p : Pt2}, normSq2 p ≠ 0 → normSq2 (Θ p) ≠ 0)
    (hΘ_tr : ∀ {p : Pt2}, normSq2 p ≠ 0 → Θ (stereoTransition2 p) = stereoTransition2 (Θ p))
    (f : SmoothSphereFn) : SmoothSphereFn where
  chart c p := f.chart c (Θ p)
  smooth c := (f.smooth c).comp hΘ
  transition p hp := by
    rw [hΘ_tr hp, f.transition (Θ p) (hΘ_ne hp)]

@[simp] lemma SmoothSphereFn.compStereoMap_chart (Θ : Pt2 → Pt2) (hΘ : ContDiff ℝ smoothOrder Θ)
    (hΘ_ne : ∀ {p : Pt2}, normSq2 p ≠ 0 → normSq2 (Θ p) ≠ 0)
    (hΘ_tr : ∀ {p : Pt2}, normSq2 p ≠ 0 → Θ (stereoTransition2 p) = stereoTransition2 (Θ p))
    (f : SmoothSphereFn) (c : Bool) (p : Pt2) :
    (SmoothSphereFn.compStereoMap Θ hΘ hΘ_ne hΘ_tr f).chart c p = f.chart c (Θ p) := rfl

/-- Linear map `f ↦ f ∘ Θ` on `SmoothSphereFn`. -/
def compStereoMapLM (Θ : Pt2 → Pt2) (hΘ : ContDiff ℝ smoothOrder Θ)
    (hΘ_ne : ∀ {p : Pt2}, normSq2 p ≠ 0 → normSq2 (Θ p) ≠ 0)
    (hΘ_tr : ∀ {p : Pt2}, normSq2 p ≠ 0 → Θ (stereoTransition2 p) = stereoTransition2 (Θ p)) :
    SmoothSphereFn →ₗ[ℝ] SmoothSphereFn where
  toFun := SmoothSphereFn.compStereoMap Θ hΘ hΘ_ne hΘ_tr
  map_add' _ _ := by ext c p; rfl
  map_smul' _ _ := by ext c p; rfl

/-- Sobolev `H^s(S²)` boundedness of `compStereoMapLM` for any `stereoTransition2`-commuting
global `C^∞` diffeomorphism `(Θ, Θ_inv)` on `Pt2` mapping `stereoDisk2 3` into `[-3, 3]²`. -/
lemma exists_sphereSobolevInner_compStereoMap_le
    (Θ Θ_inv : Pt2 → Pt2)
    (hΘ : ContDiff ℝ smoothOrder Θ)
    (hΘ_inv : ContDiff ℝ smoothOrder Θ_inv)
    (hleft : ∀ p : Pt2, Θ_inv (Θ p) = p)
    (hΘ_ne : ∀ {p : Pt2}, normSq2 p ≠ 0 → normSq2 (Θ p) ≠ 0)
    (hΘ_tr : ∀ {p : Pt2}, normSq2 p ≠ 0 → Θ (stereoTransition2 p) = stereoTransition2 (Θ p))
    (hΘ_box : ∀ {p : Pt2}, normSq2 p < 3 → Θ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3)
    (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SmoothSphereFn,
      sphereSobolevInner s (compStereoMapLM Θ hΘ hΘ_ne hΘ_tr f)
        (compStereoMapLM Θ hΘ hΘ_ne hΘ_tr f) ≤
        C * sphereSobolevInner s f f := by
  let L := compStereoMapLM Θ hΘ hΘ_ne hΘ_tr
  induction s with
  | zero =>
    let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
    let D3 : Set Pt2 := {p : Pt2 | normSq2 p < 3}
    have hD3_open : IsOpen D3 :=
      isOpen_lt differentiable_normSq2.continuous continuous_const
    have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
    have hD3_sub_B3 : D3 ⊆ B3 := fun ⟨x, y⟩ hp => by
      change x ^ 2 + y ^ 2 < 3 at hp
      exact ⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
             ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩
    have hΘ_diff : Differentiable ℝ Θ := hΘ.differentiable (by simp [smoothOrder])
    have hΘi_diff : Differentiable ℝ Θ_inv := hΘ_inv.differentiable (by simp [smoothOrder])
    have hmat_eq : ∀ M : Pt2 →L[ℝ] Pt2,
        M = mat2CLM (M (1, 0)).1 (M (0, 1)).1 (M (1, 0)).2 (M (0, 1)).2 := by
      intro M
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
      have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hxy]
      rw [map_add, map_smul, map_smul]
      exact Prod.ext (by simp [mat2CLM]; ring) (by simp [mat2CLM]; ring)
    have hdet_formula : ∀ p : Pt2,
        LinearMap.det (fderiv ℝ Θ p).toLinearMap =
          (fderiv ℝ Θ p (1, 0)).1 * (fderiv ℝ Θ p (0, 1)).2 -
          (fderiv ℝ Θ p (0, 1)).1 * (fderiv ℝ Θ p (1, 0)).2 := fun p => by
      have hm := hmat_eq (fderiv ℝ Θ p)
      conv_lhs => rw [hm]
      exact det_mat2CLM _ _ _ _
    have hdet_pos : ∀ p : Pt2, 0 < |LinearMap.det (fderiv ℝ Θ p).toLinearMap| := by
      intro p
      have hcomp : (fderiv ℝ Θ_inv (Θ p)).comp (fderiv ℝ Θ p) = ContinuousLinearMap.id ℝ Pt2 := by
        have hid : HasFDerivAt (Θ_inv ∘ Θ) (ContinuousLinearMap.id ℝ Pt2) p := by
          have heq : Θ_inv ∘ Θ = fun x : Pt2 => x := funext hleft
          rw [heq]
          exact hasFDerivAt_id p
        exact ((hΘi_diff (Θ p)).hasFDerivAt.comp p (hΘ_diff p).hasFDerivAt).unique hid
      let A := fderiv ℝ Θ_inv (Θ p)
      let B := fderiv ℝ Θ p
      have he10 := congrArg (fun M : Pt2 →L[ℝ] Pt2 => M (1, 0)) hcomp
      have he01 := congrArg (fun M : Pt2 →L[ℝ] Pt2 => M (0, 1)) hcomp
      have hB10 : B (1, 0) = (B (1, 0)).1 • ((1 : ℝ), (0 : ℝ)) + (B (1, 0)).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hB01 : B (0, 1) = (B (0, 1)).1 • ((1 : ℝ), (0 : ℝ)) + (B (0, 1)).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      change A (B (1, 0)) = (1, 0) at he10
      change A (B (0, 1)) = (0, 1) at he01
      rw [hB10, map_add, map_smul, map_smul] at he10
      rw [hB01, map_add, map_smul, map_smul] at he01
      have h11 : (B (1, 0)).1 * (A (1, 0)).1 + (B (1, 0)).2 * (A (0, 1)).1 = 1 :=
        congrArg Prod.fst he10
      have h21 : (B (1, 0)).1 * (A (1, 0)).2 + (B (1, 0)).2 * (A (0, 1)).2 = 0 :=
        congrArg Prod.snd he10
      have h12 : (B (0, 1)).1 * (A (1, 0)).1 + (B (0, 1)).2 * (A (0, 1)).1 = 0 :=
        congrArg Prod.fst he01
      have h22 : (B (0, 1)).1 * (A (1, 0)).2 + (B (0, 1)).2 * (A (0, 1)).2 = 1 :=
        congrArg Prod.snd he01
      have hmul : ((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2) *
          LinearMap.det (fderiv ℝ Θ p).toLinearMap = 1 := by
        rw [hdet_formula p]
        change ((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2) *
            ((B (1, 0)).1 * (B (0, 1)).2 - (B (0, 1)).1 * (B (1, 0)).2) = 1
        have hident :
            ((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2) *
              ((B (1, 0)).1 * (B (0, 1)).2 - (B (0, 1)).1 * (B (1, 0)).2) =
            ((B (1, 0)).1 * (A (1, 0)).1 + (B (1, 0)).2 * (A (0, 1)).1) *
              ((B (0, 1)).1 * (A (1, 0)).2 + (B (0, 1)).2 * (A (0, 1)).2) -
            ((B (0, 1)).1 * (A (1, 0)).1 + (B (0, 1)).2 * (A (0, 1)).1) *
              ((B (1, 0)).1 * (A (1, 0)).2 + (B (1, 0)).2 * (A (0, 1)).2) := by ring
        rw [hident, h11, h22, h12, h21]
        norm_num
      exact abs_pos.mpr (right_ne_zero_of_mul_eq_one hmul)
    have hdet_cont : Continuous (fun p : Pt2 => (|LinearMap.det (fderiv ℝ Θ p).toLinearMap|)⁻¹) := by
      have hfd_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ Θ) :=
        hΘ.fderiv_right (m := (⊤ : ℕ∞)) (by simp [smoothOrder])
      have hfd_c : Continuous (fderiv ℝ Θ) := hfd_cd.continuous
      have ha : Continuous (fun p : Pt2 => (fderiv ℝ Θ p (1, 0)).1) :=
        continuous_fst.comp ((ContinuousLinearMap.apply ℝ Pt2 (1, 0)).continuous.comp hfd_c)
      have hb : Continuous (fun p : Pt2 => (fderiv ℝ Θ p (0, 1)).1) :=
        continuous_fst.comp ((ContinuousLinearMap.apply ℝ Pt2 (0, 1)).continuous.comp hfd_c)
      have hc : Continuous (fun p : Pt2 => (fderiv ℝ Θ p (1, 0)).2) :=
        continuous_snd.comp ((ContinuousLinearMap.apply ℝ Pt2 (1, 0)).continuous.comp hfd_c)
      have hd : Continuous (fun p : Pt2 => (fderiv ℝ Θ p (0, 1)).2) :=
        continuous_snd.comp ((ContinuousLinearMap.apply ℝ Pt2 (0, 1)).continuous.comp hfd_c)
      have hfn : (fun p : Pt2 => (|LinearMap.det (fderiv ℝ Θ p).toLinearMap|)⁻¹) =
          fun p : Pt2 => (|(fderiv ℝ Θ p (1, 0)).1 * (fderiv ℝ Θ p (0, 1)).2 -
            (fderiv ℝ Θ p (0, 1)).1 * (fderiv ℝ Θ p (1, 0)).2|)⁻¹ := by
        ext p; rw [hdet_formula p]
      rw [hfn]
      exact (continuous_abs.comp ((ha.mul hd).sub (hb.mul hc))).inv₀
        fun p => by dsimp; rw [← hdet_formula p]; exact ne_of_gt (hdet_pos p)
    obtain ⟨M_inv, hM_inv⟩ := hB3_cpt.exists_bound_of_continuousOn hdet_cont.continuousOn
    let K_jac : ℝ := max 1 M_inv
    have hK_pos : 0 < K_jac := lt_of_lt_of_le zero_lt_one (le_max_left 1 M_inv)
    refine ⟨800 * K_jac, by positivity, fun f => ?_⟩
    let μ : Measure Pt2 := (volume : Measure ℝ).prod (volume : Measure ℝ)
    have : μ.IsAddHaarMeasure := inferInstance
    have hinj : Set.InjOn Θ D3 := fun x _ y _ hxy => by rw [← hleft x, hxy, hleft y]
    have h_each_chart : ∀ c : Bool,
        (∫ p : Pt2, psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p ∂μ) ≤
        400 * K_jac * sphereSobolevInner 0 f f := by
      intro c
      have hsupp : (∫ p : Pt2, psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p ∂μ) =
          ∫ p in D3, psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p ∂μ := by
        symm
        refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
        have hge3 : 3 ≤ normSq2 p := not_lt.mp hp
        rw [psiStereo2_eq_zero_of_ge (by linarith), zero_mul, zero_mul]
      rw [hsupp]
      have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
        (μ := μ) hD3_open.measurableSet (f := Θ) (f' := fderiv ℝ Θ)
        (fun p _ => (hΘ_diff p).hasFDerivAt.hasFDerivWithinAt)
        hinj (fun q => (f.chart c q) ^ 2)
      have hpt_le : ∀ p ∈ D3,
          psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p ≤
          (4 * K_jac) * (|LinearMap.det (fderiv ℝ Θ p).toLinearMap| * (f.chart c (Θ p)) ^ 2) := by
        intro p hp
        have hpsi : psiStereo2 p ≤ 1 := psiStereo2_le_one p
        have hrw : roundAreaWeight2 p ≤ 4 := by
          unfold roundAreaWeight2
          have hd : 1 ≤ (1 + normSq2 p) ^ 2 := by nlinarith [normSq2_nonneg p]
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hinv_le : (|LinearMap.det (fderiv ℝ Θ p).toLinearMap|)⁻¹ ≤ K_jac := by
          have h1 := hM_inv p (hD3_sub_B3 hp)
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hdet_pos p))] at h1
          exact h1.trans (le_max_right 1 M_inv)
        have h1_le_kd : 1 ≤ K_jac * |LinearMap.det (fderiv ℝ Θ p).toLinearMap| := by
          have hd := hdet_pos p
          have hm := mul_le_mul_of_nonneg_right hinv_le (le_of_lt hd)
          rwa [inv_mul_cancel₀ (ne_of_gt hd)] at hm
        have hprod_le : psiStereo2 p * roundAreaWeight2 p ≤ 4 := by
          nlinarith [psiStereo2_nonneg p, roundAreaWeight2_pos p]
        change psiStereo2 p * (f.chart c (Θ p) * f.chart c (Θ p)) * roundAreaWeight2 p ≤ _
        rw [← sq]
        nlinarith [sq_nonneg (f.chart c (Θ p))]
      have hint_lhs : IntegrableOn
          (fun p => psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p) D3 μ :=
        (integrable_psiStereo2_chart ((L f) * (L f)) c).integrableOn
      have hjac_cont : Continuous (fun p : Pt2 =>
          (4 * K_jac) * (|LinearMap.det (fderiv ℝ Θ p).toLinearMap| * (f.chart c (Θ p)) ^ 2)) := by
        have habs_c : Continuous (fun p : Pt2 => |LinearMap.det (fderiv ℝ Θ p).toLinearMap|) := by
          have hinv_inv : (fun p : Pt2 => |LinearMap.det (fderiv ℝ Θ p).toLinearMap|) =
              fun p => ((|LinearMap.det (fderiv ℝ Θ p).toLinearMap|)⁻¹)⁻¹ := by
            ext p; exact (inv_inv _).symm
          rw [hinv_inv]
          exact hdet_cont.inv₀ fun p => inv_ne_zero (ne_of_gt (hdet_pos p))
        exact continuous_const.mul (habs_c.mul (((f.continuous_chart c).comp hΘ.continuous).pow 2))
      have hint_rhs : IntegrableOn
          (fun p => (4 * K_jac) * (|LinearMap.det (fderiv ℝ Θ p).toLinearMap| * (f.chart c (Θ p)) ^ 2))
          D3 μ :=
        (hjac_cont.continuousOn.integrableOn_compact hB3_cpt).mono_set hD3_sub_B3
      have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs hD3_open.measurableSet hpt_le
      rw [MeasureTheory.integral_const_mul] at hmono
      have hsmul_eq :
          (∫ p in D3, |LinearMap.det (fderiv ℝ Θ p).toLinearMap| * (f.chart c (Θ p)) ^ 2 ∂μ) =
          ∫ q in Θ '' D3, (f.chart c q) ^ 2 ∂μ := by
        rw [hjac]; rfl
      rw [hsmul_eq] at hmono
      have himg_sub : Θ '' D3 ⊆ B3 := by
        rintro _ ⟨p, hp, rfl⟩; exact hΘ_box hp
      have hint_B3 : IntegrableOn (fun q => (f.chart c q) ^ 2) B3 μ :=
        ((f.continuous_chart c).pow 2).continuousOn.integrableOn_compact hB3_cpt
      have hsub_le : (∫ q in Θ '' D3, (f.chart c q) ^ 2 ∂μ) ≤ ∫ q in B3, (f.chart c q) ^ 2 ∂μ :=
        MeasureTheory.setIntegral_mono_set hint_B3
          (Filter.Eventually.of_forall fun q => sq_nonneg (f.chart c q))
          (Filter.Eventually.of_forall himg_sub)
      have hbox := integral_box3_chart_sq_le c f
      nlinarith
    have h0 : sphereSobolevInner 0 (L f) (L f) =
        (∫ p : Pt2, psiStereo2 p * ((L f) * (L f)).chart true p * roundAreaWeight2 p ∂μ) +
        (∫ p : Pt2, psiStereo2 p * ((L f) * (L f)).chart false p * roundAreaWeight2 p ∂μ) := by
      unfold sphereSobolevInner sphereIntegral
      rw [Fintype.sum_bool]
      dsimp [μ]
      rfl
    rw [h0]
    linarith [h_each_chart true, h_each_chart false]
  | succ s ih =>
    obtain ⟨C_s, hCs_nn, hCs⟩ := ih
    let dΘ11 : Bool → Pt2 → ℝ := fun _ p => pderivX (fun q => (Θ q).1) p
    let dΘ12 : Bool → Pt2 → ℝ := fun _ p => pderivY (fun q => (Θ q).1) p
    let dΘ21 : Bool → Pt2 → ℝ := fun _ p => pderivX (fun q => (Θ q).2) p
    let dΘ22 : Bool → Pt2 → ℝ := fun _ p => pderivY (fun q => (Θ q).2) p
    have hd11 : ContDiff ℝ smoothOrder (pderivX (fun q => (Θ q).1)) :=
      contDiff_smooth_pderivX (contDiff_fst.comp hΘ)
    have hd12 : ContDiff ℝ smoothOrder (pderivY (fun q => (Θ q).1)) :=
      contDiff_smooth_pderivY (contDiff_fst.comp hΘ)
    have hd21 : ContDiff ℝ smoothOrder (pderivX (fun q => (Θ q).2)) :=
      contDiff_smooth_pderivX (contDiff_snd.comp hΘ)
    have hd22 : ContDiff ℝ smoothOrder (pderivY (fun q => (Θ q).2)) :=
      contDiff_smooth_pderivY (contDiff_snd.comp hΘ)
    let coeff_raw : Fin 3 → Bool → Fin 3 → Pt2 → ℝ := fun j c k p =>
      (killVecX c j p * dΘ11 c p + killVecY c j p * dΘ12 c p) * killInvCoeff true c k (Θ p) +
      (killVecX c j p * dΘ21 c p + killVecY c j p * dΘ22 c p) * killInvCoeff false c k (Θ p)
    have hcoeff_cd : ∀ (j : Fin 3) (c : Bool) (k : Fin 3),
        ContDiffOn ℝ smoothOrder (coeff_raw j c k) (stereoDisk2 4) := fun j c k =>
      ((((contDiff_killVecX c j).mul hd11).add ((contDiff_killVecY c j).mul hd12)).mul
        ((contDiff_killInvCoeff true c k).comp hΘ) |>.add
       ((((contDiff_killVecX c j).mul hd21).add ((contDiff_killVecY c j).mul hd22)).mul
        ((contDiff_killInvCoeff false c k).comp hΘ))).contDiffOn
    let A_fn : Fin 3 → Bool → Fin 3 → SmoothSphereFn := fun j c k =>
      mulPsiLift c (coeff_raw j c k) (hcoeff_cd j c k)
    have hchain_killL : ∀ (j : Fin 3) (f : SmoothSphereFn),
        killL j (L f) = ∑ c : Bool, ∑ k : Fin 3, A_fn j c k * L (killL k f) := by
      intro j f
      have hloc : ∀ (c : Bool) (p : Pt2),
          (killL j (L f)).chart c p =
            ∑ k : Fin 3, coeff_raw j c k p * (L (killL k f)).chart c p := by
        intro c p
        have hdf_Θ : DifferentiableAt ℝ (f.chart c) (Θ p) :=
          (f.smooth c).differentiable (by simp [smoothOrder]) (Θ p)
        have hdΘ : DifferentiableAt ℝ Θ p :=
          hΘ.differentiable (by simp [smoothOrder]) p
        have hpx : pderivX (fun q => f.chart c (Θ q)) p =
            dΘ11 c p * pderivX (f.chart c) (Θ p) + dΘ21 c p * pderivY (f.chart c) (Θ p) := by
          dsimp [dΘ11, dΘ21]
          unfold pderivX pderivY
          have hc_fd := (hdf_Θ.hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
          change (fderiv ℝ (f.chart c ∘ Θ) p) (1, 0) = _
          rw [hc_fd, ContinuousLinearMap.comp_apply]
          have hd1 : fderiv ℝ (fun q => (Θ q).1) p (1, 0) = (fderiv ℝ Θ p (1, 0)).1 := by
            have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
            exact congrArg (fun M => M (1, 0)) h1
          have hd2 : fderiv ℝ (fun q => (Θ q).2) p (1, 0) = (fderiv ℝ Θ p (1, 0)).2 := by
            have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
            exact congrArg (fun M => M (1, 0)) h2
          have hv : fderiv ℝ Θ p (1, 0) =
              (fderiv ℝ (fun q => (Θ q).1) p (1, 0)) • ((1 : ℝ), (0 : ℝ)) +
              (fderiv ℝ (fun q => (Θ q).2) p (1, 0)) • ((0 : ℝ), (1 : ℝ)) := by
            rw [hd1, hd2]; ext <;> simp
          rw [hv, map_add, map_smul, map_smul]
          simp [mul_comm]
        have hpy : pderivY (fun q => f.chart c (Θ q)) p =
            dΘ12 c p * pderivX (f.chart c) (Θ p) + dΘ22 c p * pderivY (f.chart c) (Θ p) := by
          dsimp [dΘ12, dΘ22]
          unfold pderivX pderivY
          have hc_fd := (hdf_Θ.hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
          change (fderiv ℝ (f.chart c ∘ Θ) p) (0, 1) = _
          rw [hc_fd, ContinuousLinearMap.comp_apply]
          have hd1 : fderiv ℝ (fun q => (Θ q).1) p (0, 1) = (fderiv ℝ Θ p (0, 1)).1 := by
            have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
            exact congrArg (fun M => M (0, 1)) h1
          have hd2 : fderiv ℝ (fun q => (Θ q).2) p (0, 1) = (fderiv ℝ Θ p (0, 1)).2 := by
            have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
            exact congrArg (fun M => M (0, 1)) h2
          have hv : fderiv ℝ Θ p (0, 1) =
              (fderiv ℝ (fun q => (Θ q).1) p (0, 1)) • ((1 : ℝ), (0 : ℝ)) +
              (fderiv ℝ (fun q => (Θ q).2) p (0, 1)) • ((0 : ℝ), (1 : ℝ)) := by
            rw [hd1, hd2]; ext <;> simp
          rw [hv, map_add, map_smul, map_smul]
          simp [mul_comm]
        have hkx := pderivDir_chart_eq_sum_killL true c f (Θ p)
        have hky := pderivDir_chart_eq_sum_killL false c f (Θ p)
        dsimp [pderivDir] at hkx hky
        change killVecX c j p * pderivX (fun q => f.chart c (Θ q)) p +
            killVecY c j p * pderivY (fun q => f.chart c (Θ q)) p = _
        rw [hpx, hpy, hkx, hky]
        dsimp [coeff_raw, L, compStereoMapLM, SmoothSphereFn.compStereoMap]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      ext c₀ p
      rw [SmoothSphereFn.sum_chart, Fintype.sum_bool,
          SmoothSphereFn.sum_chart, SmoothSphereFn.sum_chart]
      have hsame : ∀ c : Bool,
          (∑ k : Fin 3, (A_fn j c k * L (killL k f)).chart c p) =
          psiStereo2 p * (killL j (L f)).chart c p := by
        intro c
        rw [hloc c p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [SmoothSphereFn.mul_chart, A_fn, mulPsiLift_chart_same]
        ring
      have hopp_false :
          (∑ k : Fin 3, (A_fn j true k * L (killL k f)).chart false p) =
          (if (1 / 3 : ℝ) < normSq2 p then psiStereo2 (stereoTransition2 p) else 0) *
            (killL j (L f)).chart false p := by
        by_cases h13 : (1 / 3 : ℝ) < normSq2 p
        · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
          simp only [h13, ↓reduceIte]
          rw [← (killL j (L f)).transition_symm hne, hloc true (stereoTransition2 p),
              Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (mulPsiLift true (coeff_raw j true k) (hcoeff_cd j true k)).chart (!true) p *
              (L (killL k f)).chart false p = _
          rw [mulPsiLift_chart_opp]
          simp only [h13, ↓reduceIte, ← (L (killL k f)).transition_symm hne]
          ring
        · simp only [h13, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun k _ => ?_
          change (mulPsiLift true (coeff_raw j true k) (hcoeff_cd j true k)).chart (!true) p *
              (L (killL k f)).chart false p = 0
          rw [mulPsiLift_chart_opp]
          simp only [h13, ↓reduceIte, zero_mul]
      have hopp_true :
          (∑ k : Fin 3, (A_fn j false k * L (killL k f)).chart true p) =
          (if (1 / 3 : ℝ) < normSq2 p then psiStereo2 (stereoTransition2 p) else 0) *
            (killL j (L f)).chart true p := by
        by_cases h13 : (1 / 3 : ℝ) < normSq2 p
        · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
          simp only [h13, ↓reduceIte]
          rw [← (killL j (L f)).transition p hne, hloc false (stereoTransition2 p),
              Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (mulPsiLift false (coeff_raw j false k) (hcoeff_cd j false k)).chart (!false) p *
              (L (killL k f)).chart true p = _
          rw [mulPsiLift_chart_opp]
          simp only [h13, ↓reduceIte, ← (L (killL k f)).transition p hne]
          ring
        · simp only [h13, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun k _ => ?_
          change (mulPsiLift false (coeff_raw j false k) (hcoeff_cd j false k)).chart (!false) p *
              (L (killL k f)).chart true p = 0
          rw [mulPsiLift_chart_opp]
          simp only [h13, ↓reduceIte, zero_mul]
      cases c₀
      · rw [hopp_false, hsame false]
        by_cases h13 : (1 / 3 : ℝ) < normSq2 p
        · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
          simp only [h13, ↓reduceIte]
          linear_combination -((killL j (L f)).chart false p) * (psiStereo2_partition hne)
        · simp only [h13, ↓reduceIte, zero_mul, zero_add]
          rw [psiStereo2_eq_one_of_le (by linarith [not_lt.mp h13]), one_mul]
      · rw [hsame true, hopp_true]
        by_cases h13 : (1 / 3 : ℝ) < normSq2 p
        · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
          simp only [h13, ↓reduceIte]
          linear_combination -((killL j (L f)).chart true p) * (psiStereo2_partition hne)
        · simp only [h13, ↓reduceIte, zero_mul, add_zero]
          rw [psiStereo2_eq_one_of_le (by linarith [not_lt.mp h13]), one_mul]
    choose M_mul hM_mul_nn hM_mul using fun (j : Fin 3) (c : Bool) (k : Fin 3) =>
      exists_sphereSobolevInner_mul_smooth_le s (A_fn j c k)
    let M_sum : ℝ := ∑ j : Fin 3, ∑ c : Bool, ∑ k : Fin 3, M_mul j c k
    have hM_sum_nn : 0 ≤ M_sum :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun c _ =>
        Finset.sum_nonneg fun k _ => hM_mul_nn j c k
    refine ⟨C_s + 6 * M_sum * C_s, by positivity, fun f => ?_⟩
    have hrec : sphereSobolevInner (s + 1) (L f) (L f) =
        sphereSobolevInner s (L f) (L f) +
        ∑ j : Fin 3, sphereSobolevInner s (killL j (L f)) (killL j (L f)) := rfl
    have hrec_f : sphereSobolevInner (s + 1) f f =
        sphereSobolevInner s f f + ∑ k : Fin 3, sphereSobolevInner s (killL k f) (killL k f) := rfl
    have hs_le_f : sphereSobolevInner s f f ≤ sphereSobolevInner (s + 1) f f := by
      rw [hrec_f]
      have hsum_nn : 0 ≤ ∑ k : Fin 3, sphereSobolevInner s (killL k f) (killL k f) :=
        Finset.sum_nonneg fun k _ => sphereSobolevInner_self_nonneg s (killL k f)
      linarith
    have h0_le : sphereSobolevInner s (L f) (L f) ≤ C_s * sphereSobolevInner (s + 1) f f :=
      (hCs f).trans (mul_le_mul_of_nonneg_left hs_le_f hCs_nn)
    have hj_le : ∀ j : Fin 3,
        sphereSobolevInner s (killL j (L f)) (killL j (L f)) ≤
        6 * (∑ c : Bool, ∑ k : Fin 3, M_mul j c k) * C_s *
          sphereSobolevInner (s + 1) f f := by
      intro j
      rw [hchain_killL j f]
      let gck : Bool → Fin 3 → SmoothSphereFn := fun c k => A_fn j c k * L (killL k f)
      have hcs6 : ‖smoothToSphereH s (∑ c : Bool, ∑ k : Fin 3, gck c k)‖ ^ 2 ≤
          6 * ∑ c : Bool, ∑ k : Fin 3, ‖smoothToSphereH s (gck c k)‖ ^ 2 := by
        have htri : ‖smoothToSphereH s (∑ c : Bool, ∑ k : Fin 3, gck c k)‖ ≤
            ∑ c : Bool, ∑ k : Fin 3, ‖smoothToSphereH s (gck c k)‖ := by
          change ‖smoothToSphereHLM s (∑ c : Bool, ∑ k : Fin 3, gck c k)‖ ≤ _
          rw [map_sum]
          refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun c _ => ?_)
          change ‖smoothToSphereHLM s (∑ k : Fin 3, gck c k)‖ ≤ _
          rw [map_sum]
          exact norm_sum_le Finset.univ _
        have hsq1 : ‖smoothToSphereH s (∑ c : Bool, ∑ k : Fin 3, gck c k)‖ ^ 2 ≤
            (∑ c : Bool, ∑ k : Fin 3, ‖smoothToSphereH s (gck c k)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        refine hsq1.trans ?_
        simp only [Fintype.sum_bool, Fin.sum_univ_three]
        nlinarith [sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck true 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck true 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck false 0)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck false 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck false 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 1)‖ - ‖smoothToSphereH s (gck true 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 1)‖ - ‖smoothToSphereH s (gck false 0)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 1)‖ - ‖smoothToSphereH s (gck false 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 1)‖ - ‖smoothToSphereH s (gck false 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 2)‖ - ‖smoothToSphereH s (gck false 0)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 2)‖ - ‖smoothToSphereH s (gck false 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 2)‖ - ‖smoothToSphereH s (gck false 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck false 0)‖ - ‖smoothToSphereH s (gck false 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck false 0)‖ - ‖smoothToSphereH s (gck false 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck false 1)‖ - ‖smoothToSphereH s (gck false 2)‖)]
      simp only [norm_sq_smoothToSphereH, gck] at hcs6
      have hterm_le : ∀ (c : Bool) (k : Fin 3),
          sphereSobolevInner s (A_fn j c k * L (killL k f)) (A_fn j c k * L (killL k f)) ≤
          M_mul j c k * (C_s * sphereSobolevInner (s + 1) f f) := by
        intro c k
        have h1 := hM_mul j c k (L (killL k f))
        have h2 := hCs (killL k f)
        have h3 : sphereSobolevInner s (killL k f) (killL k f) ≤ sphereSobolevInner (s + 1) f f := by
          rw [hrec_f]
          have hs_nn : 0 ≤ sphereSobolevInner s f f := sphereSobolevInner_self_nonneg s f
          have hsum_le : sphereSobolevInner s (killL k f) (killL k f) ≤
              ∑ m : Fin 3, sphereSobolevInner s (killL m f) (killL m f) :=
            Finset.single_le_sum (fun m _ => sphereSobolevInner_self_nonneg s (killL m f))
              (Finset.mem_univ k)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 hCs_nn)) (hM_mul_nn j c k))
      have hsum_ck :
          (∑ c : Bool, ∑ k : Fin 3,
            sphereSobolevInner s (A_fn j c k * L (killL k f)) (A_fn j c k * L (killL k f))) ≤
          (∑ c : Bool, ∑ k : Fin 3, M_mul j c k) * (C_s * sphereSobolevInner (s + 1) f f) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => hterm_le c k
      have h6 := mul_le_mul_of_nonneg_left hsum_ck (by norm_num : (0 : ℝ) ≤ 6)
      linarith
    have hsum_j :
        (∑ j : Fin 3, sphereSobolevInner s (killL j (L f)) (killL j (L f))) ≤
        6 * M_sum * C_s * sphereSobolevInner (s + 1) f f := by
      calc (∑ j : Fin 3, sphereSobolevInner s (killL j (L f)) (killL j (L f)))
          ≤ ∑ j : Fin 3, (6 * (∑ c : Bool, ∑ k : Fin 3, M_mul j c k) * C_s *
              sphereSobolevInner (s + 1) f f) :=
            Finset.sum_le_sum fun j _ => hj_le j
        _ = 6 * M_sum * C_s * sphereSobolevInner (s + 1) f f := by
            dsimp [M_sum]
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hrec]
    linarith

lemma normSq2_thetaFwd_ne_zero (b : ℝ) {p : Pt2} (hp : normSq2 p ≠ 0) :
    normSq2 (thetaFwd b p) ≠ 0 := by
  rw [normSq2_thetaFwd]
  unfold thetaRadialPsi
  exact mul_ne_zero hp (pow_ne_zero 2 (ne_of_gt (thetaExpFactor_pos b _)))

lemma normSq2_thetaInv_ne_zero {b : ℝ} (hb : |b| < 1) {q : Pt2} (hq : normSq2 q ≠ 0) :
    normSq2 (thetaInv b q) ≠ 0 := by
  intro h0
  have hxy : thetaInv b q = (0, 0) := by
    rcases hpair : thetaInv b q with ⟨x, y⟩
    rw [hpair] at h0
    unfold normSq2 at h0; dsimp at h0
    ext <;> dsimp <;> nlinarith [sq_nonneg x, sq_nonneg y]
  have hq0 : q = thetaFwd b (0, 0) := by
    conv_lhs => rw [← thetaFwd_thetaInv hb q]
    rw [hxy]
  rw [hq0] at hq
  apply hq
  simp [thetaFwd, normSq2]

/-- Pullback `u ↦ u ∘ Θ_b` on `SphereH s` (`|b| < 1`). -/
def thetaPullbackCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  let h := exists_sphereSobolevInner_compStereoMap_le
    (thetaFwd b) (thetaInv b) (contDiff_thetaFwd b) (contDiff_thetaInv hb)
    (thetaInv_thetaFwd hb) (normSq2_thetaFwd_ne_zero b) (thetaFwd_stereoTransition2 b)
    (thetaFwd_maps_disk3_to_box3 hb) s
  extendSmoothCLM s s
    (compStereoMapLM (thetaFwd b) (contDiff_thetaFwd b)
      (normSq2_thetaFwd_ne_zero b) (thetaFwd_stereoTransition2 b))
    (Real.sqrt h.choose) (Real.sqrt_nonneg _)
    fun f => by rw [Real.sq_sqrt h.choose_spec.1]; exact h.choose_spec.2 f

/-- Pushforward `u ↦ u ∘ Θ_b⁻¹` on `SphereH s` (`|b| < 1`). -/
def thetaPushforwardCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  let h := exists_sphereSobolevInner_compStereoMap_le
    (thetaInv b) (thetaFwd b) (contDiff_thetaInv hb) (contDiff_thetaFwd b)
    (thetaFwd_thetaInv hb) (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb)
    (thetaInv_maps_disk3_to_box3 hb) s
  extendSmoothCLM s s
    (compStereoMapLM (thetaInv b) (contDiff_thetaInv hb)
      (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb))
    (Real.sqrt h.choose) (Real.sqrt_nonneg _)
    fun f => by rw [Real.sq_sqrt h.choose_spec.1]; exact h.choose_spec.2 f

@[simp] lemma thetaPullbackCLM_smooth (b : ℝ) (hb : |b| < 1) (s : ℕ) (f : SmoothSphereFn) :
    thetaPullbackCLM b hb s (smoothToSphereH s f) =
      smoothToSphereH s
        (SmoothSphereFn.compStereoMap (thetaFwd b) (contDiff_thetaFwd b)
          (normSq2_thetaFwd_ne_zero b) (thetaFwd_stereoTransition2 b) f) := by
  unfold thetaPullbackCLM
  exact extendSmoothCLM_smooth s s _ _ _ _ f

@[simp] lemma thetaPushforwardCLM_smooth (b : ℝ) (hb : |b| < 1) (s : ℕ) (f : SmoothSphereFn) :
    thetaPushforwardCLM b hb s (smoothToSphereH s f) =
      smoothToSphereH s
        (SmoothSphereFn.compStereoMap (thetaInv b) (contDiff_thetaInv hb)
          (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb) f) := by
  unfold thetaPushforwardCLM
  exact extendSmoothCLM_smooth s s _ _ _ _ f

/-- Global uniformization isomorphism `Θ_b^* : SphereH s ≃L[ℝ] SphereH s` for every `|b| < 1`
and every `s ∈ ℕ`. -/
def thetaPullbackSphereEquiv (b : ℝ) (hb : |b| < 1) (s : ℕ) : SphereH s ≃L[ℝ] SphereH s :=
  ContinuousLinearEquiv.equivOfInverse
    (thetaPullbackCLM b hb s)
    (thetaPushforwardCLM b hb s)
    (fun u => congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (thetaPushforwardCLM b hb s).comp (thetaPullbackCLM b hb s))
      (L₂ := ContinuousLinearMap.id ℝ (SphereH s)) fun f => by
        dsimp
        rw [thetaPullbackCLM_smooth, thetaPushforwardCLM_smooth]
        congr 1; ext c p
        change f.chart c (thetaFwd b (thetaInv b p)) = f.chart c p
        rw [thetaFwd_thetaInv hb])) u)
    (fun u => congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (thetaPullbackCLM b hb s).comp (thetaPushforwardCLM b hb s))
      (L₂ := ContinuousLinearMap.id ℝ (SphereH s)) fun f => by
        dsimp
        rw [thetaPushforwardCLM_smooth, thetaPullbackCLM_smooth]
        congr 1; ext c p
        change f.chart c (thetaInv b (thetaFwd b p)) = f.chart c p
        rw [thetaInv_thetaFwd hb])) u)

lemma halfTurnCLM_thetaPullback (b : ℝ) (hb : |b| < 1) (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (thetaPullbackCLM b hb s u) = thetaPullbackCLM b hb s (halfTurnCLM s u) := by
  refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
    (L₁ := (halfTurnCLM s).comp (thetaPullbackCLM b hb s))
    (L₂ := (thetaPullbackCLM b hb s).comp (halfTurnCLM s)) fun f => ?_)) u
  dsimp
  rw [thetaPullbackCLM_smooth, halfTurnCLM_smooth, halfTurnCLM_smooth, thetaPullbackCLM_smooth]
  congr 1; ext c p
  change f.chart c (thetaFwd b (halfTurn2 p)) = f.chart c (halfTurn2 (thetaFwd b p))
  rw [thetaFwd_halfTurn2]

/-- **`R_π`-Even Global Uniformization Isomorphism `thetaPullbackEquiv`**:
`Θ_b^* : SphereEvenH s ≃L[ℝ] SphereEvenH s` for every `|b| < 1` and every `s ∈ ℕ`. -/
def thetaPullbackEquiv (b : ℝ) (hb : |b| < 1) (s : ℕ) : SphereEvenH s ≃L[ℝ] SphereEvenH s :=
  restrictSphereEvenEquiv (thetaPullbackSphereEquiv b hb s) (halfTurnCLM_thetaPullback b hb s)

lemma evalChartH_thetaPullbackCLM {s : ℕ} (hs : 2 ≤ s) (b : ℝ) (hb : |b| < 1)
    (u : SphereH s) (c : Bool) (p : Pt2) :
    evalChartH s hs (thetaPullbackCLM b hb s u) c p =
      evalChartH s hs u c (thetaFwd b p) := by
  have hcont_eval : ∀ (c' : Bool) (q : Pt2), Continuous (fun w : SphereH s => evalChartH s hs w c' q) := by
    intro c' q
    unfold evalChartH
    split_ifs with hq
    · exact (evalIterPDerivCLM s [] hs c' q hq).continuous
    · exact (evalIterPDerivCLM s [] hs (!c') (stereoTransition2 q) _).continuous
  refine congrFun (eq_of_smoothToSphereH_eq
    ((hcont_eval c p).comp (thetaPullbackCLM b hb s).continuous)
    (hcont_eval c (thetaFwd b p)) fun f => ?_) u
  dsimp
  rw [thetaPullbackCLM_smooth, evalChartH_smooth, evalChartH_smooth]
  rfl

end TruthMines.SubextremalKerrHorizonGluing
