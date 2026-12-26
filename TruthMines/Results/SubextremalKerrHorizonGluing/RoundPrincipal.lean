module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereSobolev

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

end TruthMines.SubextremalKerrHorizonGluing
