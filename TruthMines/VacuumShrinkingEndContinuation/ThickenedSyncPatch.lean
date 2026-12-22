module

public import TruthMines.VacuumShrinkingEndContinuation.ReducedWaveExistence
public import TruthMines.VacuumShrinkingEndContinuation.GlobalCausality

/-!
# Thickened Synchronous Tip Patch, Causal Convexity, and Parallel-Tetrad Uniqueness (Stage IVb)

Implements the local-to-global causal and PDE uniqueness bridge of **Proof IV**:

1. **Section 1 — Cone Past-Trapping and Global Causal Convexity in `(M, dev)`**:
   * Backward ODE integration along `n • T_adm = ∂_0 - β^i ∂_i` inside `shrinkingCone4 R` down to
     `t = -R`, showing every point of `shrinkingCone4 R` lies in `J⁺(Σ)` and every point with
     `-R < q 0` is reached by a future-directed causal curve from `coneBaseMargin4 R W.δ_base`.
   * Past-trapping for `Φ '' fullOpenCone4 R` in `M`: any future-directed causal segment in `M`
     ending in `Φ '' fullOpenCone4 R` either remains inside `Φ '' fullOpenCone4 R` or enters across
     `q 0 = -R`; combined with `W.base_acausal`, `Φ '' fullOpenCone4 R` is globally causally convex
     in `(M, dev)`.
2. **Section 2 — Thickened Synchronous Vacuum Patch `ThickenedSyncPatchData4`**:
   * Smoothly thickens `{z ∈ T.U_sync | z 0 < D.L_trans (spatialPart4 z)}` across the missing tip
     `0 : SpacetimePt4` inside `T.U_sync` via `z 0 - D.L_trans x < b₀ exp(-K₂ z 0) χ(x)`,
     establishes past-subset invariance of `P_old`, upper-boundary causal monotonicity on
     `P \ P_old`, closed-form synchronous push-up `σ(τ) = τ - ε exp(-(2 C_h + 1)(τ - u_z))`, and
     compactness of truncated causal pasts above `u_slice`.
3. **Section 3 — Parallel-Tetrad Bianchi Hyperbolic Uniqueness for Synchronous Vacuum Metrics**:
   * Propagates an orthonormal spatial triad along `e_0 = ∂_0` for two `C^∞` synchronous Einstein
     vacuum metrics `g, g̃` agreeing near `u = u_slice`, derives the linear difference bounds for
     `(δe, δω, δE, δB)` with Lagrange-identity characteristic light-cone flux coercivity, and proves
     `g = g̃` across the compact truncated causal past via backwards frozen-metric frustum energy
     estimates and Arzelà–Ascoli polygonal causal limits.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ## Section 1. Cone Past-Trapping and Global Causal Convexity in `(M, dev)` -/

/-- If `f : ℝ → ℝ` is continuous on `[a, b]` (`a ≤ b`) and has zero derivative on `(a, b)`, then
`f b = f a`. -/
private lemma eq_endpoints_of_hasDerivAt_zero {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ u ∈ Ioo a b, HasDerivAt f 0 u) :
    f b = f a := by
  have hmono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont
      (fun u hu => by rw [interior_Icc] at hu; exact (hd u hu).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  have hanti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
      (fun u hu => by rw [interior_Icc] at hu; exact (hd u hu).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

/-- Linearity of `dev.pullbackTimePairing Φ q V` with respect to positive scalar multiplication on
`V`. -/
lemma pullbackTimePairing_smul {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (Φ : SpacetimePt4 → M) (q : SpacetimePt4)
    (c : ℝ) (V : Fin 4 → ℝ) :
    dev.pullbackTimePairing Φ q (fun μ => c * V μ) =
      c * dev.pullbackTimePairing Φ q V := by
  dsimp only [VacuumDevelopment4.pullbackTimePairing, pullbackTimePairingAtlas4]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h1 : (∑ α : Fin 4,
      pderivE4 α (fun y => (Classical.choose (dev.atlas.covers (Φ q))) (Φ y) μ) q * (c * V α)) =
      c * ∑ α : Fin 4,
        pderivE4 α (fun y => (Classical.choose (dev.atlas.covers (Φ q))) (Φ y) μ) q * V α := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [h1]
  ring

/-- Unit-time rescaled ADM observer vector field `V_obs(p) = n(p) T_adm(p) = ∂_0 - β^i(p) ∂_i` on
`SpacetimePt4`. -/
def rescaledAdmObserver4 (g4 : Sym2Field4) (p : SpacetimePt4) : SpacetimePt4 :=
  ∑ μ : Fin 4, (admLapse4 g4 p * admObserverVec4 g4 p μ) • basisE4 μ

lemma rescaledAdmObserver4_zero {g4 : Sym2Field4} {p : SpacetimePt4}
    (hn : 0 < admLapse4 g4 p) :
    rescaledAdmObserver4 g4 p 0 = 1 := by
  dsimp only [rescaledAdmObserver4]
  rw [piLp_sum_apply, Finset.sum_eq_single 0]
  · have hb0 : basisE4 0 0 = 1 := by simp [basisE4, EuclideanSpace.single]
    simp only [PiLp.smul_apply, smul_eq_mul, hb0, mul_one]
    have hT0 : admObserverVec4 g4 p 0 = (admLapse4 g4 p)⁻¹ := rfl
    rw [hT0]
    exact mul_inv_cancel₀ hn.ne'
  · intro μ _ hμ
    have hb : basisE4 μ 0 = 0 := by simp [basisE4, EuclideanSpace.single, Ne.symm hμ]
    simp only [PiLp.smul_apply, smul_eq_mul, hb, mul_zero]
  · intro h; exact (h (Finset.mem_univ 0)).elim

lemma rescaledAdmObserver4_apply (g4 : Sym2Field4) (p : SpacetimePt4) (μ : Fin 4) :
    rescaledAdmObserver4 g4 p μ = admLapse4 g4 p * admObserverVec4 g4 p μ := by
  dsimp only [rescaledAdmObserver4]
  rw [piLp_sum_apply, Finset.sum_eq_single μ]
  · have hb : basisE4 μ μ = 1 := by simp [basisE4, EuclideanSpace.single]
    simp only [PiLp.smul_apply, smul_eq_mul, hb, mul_one]
  · intro ν _ hν
    have hb : basisE4 ν μ = 0 := by simp [basisE4, EuclideanSpace.single, Ne.symm hν]
    simp only [PiLp.smul_apply, smul_eq_mul, hb, mul_zero]
  · intro h; exact (h (Finset.mem_univ μ)).elim

/-- Compact truncated cone `K_strip = {q | -R ≤ q 0 ≤ t_top ∧ ‖spatialPart4 q‖ ≤ -q 0}`. -/
lemma isCompact_truncated_shrinkingCone4 (R t_top : ℝ) :
    IsCompact {q : SpacetimePt4 | -R ≤ q 0 ∧ q 0 ≤ t_top ∧ ‖spatialPart4 q‖ ≤ -q 0} := by
  let S := {q : SpacetimePt4 | -R ≤ q 0 ∧ q 0 ≤ t_top ∧ ‖spatialPart4 q‖ ≤ -q 0}
  have hcl : IsClosed S :=
    (isClosed_le continuous_const (coordCLM4 0).continuous).inter
      ((isClosed_le (coordCLM4 0).continuous continuous_const).inter
        (isClosed_le continuous_spatialPart4.norm (coordCLM4 0).continuous.neg))
  let B : ℝ := max (|R|) (|t_top|) + |R| + 1
  refine (isCompact_closedBall (0 : SpacetimePt4) B).of_isClosed_subset hcl fun q hq => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hq0_abs : |q 0| ≤ max (|R|) (|t_top|) := by
    rw [abs_le]
    exact ⟨by linarith [hq.1, le_abs_self R, le_max_left (|R|) (|t_top|)],
           by linarith [hq.2.1, le_abs_self t_top, le_max_right (|R|) (|t_top|)]⟩
  have hsp_le : ‖spatialPart4 q‖ ≤ |R| := by
    linarith [hq.1, hq.2.2, le_abs_self R]
  have hsq : ‖q‖ ^ 2 ≤ B ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have hsp_sq : ‖spatialPart4 q‖ ^ 2 =
        ‖q 1‖ ^ 2 + ‖q 2‖ ^ 2 + ‖q 3‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      rfl
    have h0_sq : ‖q 0‖ ^ 2 ≤ (max (|R|) (|t_top|)) ^ 2 := by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hq0_abs 2
    have hsp_sq_le : ‖spatialPart4 q‖ ^ 2 ≤ |R| ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsp_le 2
    have hB_pos : 0 ≤ max (|R|) (|t_top|) := le_trans (abs_nonneg R) (le_max_left _ _)
    dsimp only [B]
    nlinarith [abs_nonneg R, hB_pos, h0_sq, hsp_sq, hsp_sq_le]
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  nlinarith [norm_nonneg q, hB_nn, hsq]

/-- Local congruence of `dev.pullbackMetric` and `dev.pullbackTimePairing` when `Φ₁ =ᶠ[nhds q] Φ₂`. -/
lemma pullbackMetric_and_timePairing_congr_nhds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {Φ₁ Φ₂ : SpacetimePt4 → M} {q : SpacetimePt4}
    (hev : Φ₁ =ᶠ[nhds q] Φ₂) :
    dev.pullbackMetric Φ₁ q = dev.pullbackMetric Φ₂ q ∧
    ∀ V : Fin 4 → ℝ, dev.pullbackTimePairing Φ₁ q V = dev.pullbackTimePairing Φ₂ q V := by
  have hq : Φ₁ q = Φ₂ q := hev.self_of_nhds
  let e₀ := Classical.choose (dev.atlas.covers (Φ₂ q))
  have hch : Classical.choose (dev.atlas.covers (Φ₁ q)) = e₀ := by
    dsimp only [e₀]; rw [hq]
  have hpderiv : ∀ (α μ : Fin 4),
      pderivE4 α (fun y => e₀ (Φ₁ y) μ) q = pderivE4 α (fun y => e₀ (Φ₂ y) μ) q := by
    intro α μ
    have hev_μ : (fun y => e₀ (Φ₁ y) μ) =ᶠ[nhds q] (fun y => e₀ (Φ₂ y) μ) :=
      hev.fun_comp fun m => e₀ m μ
    exact congrArg (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 α)) hev_μ.fderiv_eq
  constructor
  · ext α β
    unfold VacuumDevelopment4.pullbackMetric pullbackMetricAtlas4
    dsimp only [Matrix.of_apply]
    rw [hch, hq]
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
        dev.gChart e₀ (e₀ (Φ₂ q)) μ ν *
          pderivE4 α (fun y => e₀ (Φ₁ y) μ) q *
          pderivE4 β (fun y => e₀ (Φ₁ y) ν) q) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        dev.gChart e₀ (e₀ (Φ₂ q)) μ ν *
          pderivE4 α (fun y => e₀ (Φ₂ y) μ) q *
          pderivE4 β (fun y => e₀ (Φ₂ y) ν) q
    simp_rw [hpderiv]
  · intro V
    unfold VacuumDevelopment4.pullbackTimePairing pullbackTimePairingAtlas4
    dsimp only
    rw [hch, hq]
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
        dev.gChart e₀ (e₀ (Φ₂ q)) μ ν *
          (∑ α : Fin 4, pderivE4 α (fun y => e₀ (Φ₁ y) μ) q * V α) *
          dev.timeVec e₀ (e₀ (Φ₂ q)) ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        dev.gChart e₀ (e₀ (Φ₂ q)) μ ν *
          (∑ α : Fin 4, pderivE4 α (fun y => e₀ (Φ₂ y) μ) q * V α) *
          dev.timeVec e₀ (e₀ (Φ₂ q)) ν
    simp_rw [hpderiv]

/-- **Backward ADM Observer Shooting to the Base `t = -R`**:
On any `StrictlyOutflowingWindow4 dev R Λ Φ` (`0 < R`), every `q₀ ∈ shrinkingCone4 R` with
`-R < q₀ 0` is reached from some `b ∈ coneBaseMargin4 R W.δ_base` (`b 0 = -R`,
`‖spatialPart4 b‖ < R`) via a non-trivial future-directed causal curve inside `shrinkingCone4 R`,
and every `q ∈ shrinkingCone4 R` belongs to `inCausalFutureOfSet4 dev dev.cauchySlice`. -/
theorem forall_shrinkingCone_inCausalFuture_and_reaches_from_base {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (_hR : 0 < R)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ) :
    (∀ q₀ ∈ shrinkingCone4 R, -R < q₀ 0 →
      ∃ b ∈ coneBaseMargin4 R W.δ_base,
        b 0 = -R ∧ ‖spatialPart4 b‖ < R ∧
        HasFutureCausalCurve4 dev (Φ b) (Φ q₀)) ∧
    (∀ q ∈ shrinkingCone4 R, inCausalFutureOfSet4 dev dev.cauchySlice (Φ q)) := by
  let g4 := dev.pullbackMetric Φ
  let U_adm := windowAdmOpen4 W.toShrinkingVacuumEndWindow4
  obtain ⟨hUadm_open, hcone_sub_adm, hvac_adm, hg4_cd, hT_cd, _, hpt_adm⟩ :=
    windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
  have hn_eq : ∀ p ∈ U_adm, admLapse4 g4 p = (admObserverVec4 g4 p 0)⁻¹ := by
    intro p _
    have hT0 : admObserverVec4 g4 p 0 = (admLapse4 g4 p)⁻¹ := rfl
    rw [hT0, inv_inv]
  have hn_cd : ContDiffOn ℝ (⊤ : ℕ∞) (admLapse4 g4) U_adm := by
    refine ((hT_cd 0).inv fun p hp => ?_).congr hn_eq
    have hT0 : admObserverVec4 g4 p 0 = (admLapse4 g4 p)⁻¹ := rfl
    rw [hT0]
    exact inv_ne_zero (hpt_adm p hp).1.ne'
  have hV_cd : ContDiffOn ℝ (⊤ : ℕ∞) (rescaledAdmObserver4 g4) U_adm :=
    ContDiffOn.sum fun μ _ => (hn_cd.mul (hT_cd μ)).smul contDiffOn_const
  have hshoot : ∀ q₀ ∈ shrinkingCone4 R, -R < q₀ 0 →
      ∃ b ∈ coneBaseMargin4 R W.δ_base,
        b 0 = -R ∧ ‖spatialPart4 b‖ < R ∧
        HasFutureCausalCurve4 dev (Φ b) (Φ q₀) := by
    intro q₀ hq₀ hgt_R
    let K_strip : Set SpacetimePt4 :=
      {q : SpacetimePt4 | -R ≤ q 0 ∧ q 0 ≤ q₀ 0 ∧ ‖spatialPart4 q‖ ≤ -q 0}
    have hK_comp : IsCompact K_strip := isCompact_truncated_shrinkingCone4 R (q₀ 0)
    have hK_sub_cone : K_strip ⊆ shrinkingCone4 R := fun q hq =>
      ⟨hq.1, lt_of_le_of_lt hq.2.1 hq₀.2.1, hq.2.2⟩
    have hK_sub_adm : K_strip ⊆ U_adm := hK_sub_cone.trans hcone_sub_adm
    obtain ⟨U_eq, V_ext, K_lip, hUeq_open, hK_Ueq, hUeq_adm, hVext_cd, hVext_eq, hKlip_nn, hKlip⟩ :=
      exists_global_smooth_extension_on_compact hK_comp hUadm_open hK_sub_adm hV_cd
    obtain ⟨flow, hflow_cd, hflow_zero, hflow_ode, _⟩ :=
      exists_global_smooth_ode_flow hVext_cd hKlip_nn hKlip
    let L₀ : ℝ := q₀ 0 + R
    have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; linarith
    let γ_back : ℝ → SpacetimePt4 := fun τ => flow (-τ) q₀
    have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ_back :=
      hflow_cd.comp ((contDiff_id.neg).prodMk contDiff_const)
    have hγ0 : γ_back 0 = q₀ := by dsimp only [γ_back]; rw [neg_zero, hflow_zero]
    have hγ_d : ∀ τ : ℝ, HasDerivAt γ_back (- V_ext (γ_back τ)) τ := by
      intro τ
      have hneg : HasDerivAt (fun r : ℝ => -r) (-1) τ := (hasDerivAt_id' τ).neg
      have h1 := (hflow_ode (-τ) q₀).scomp τ hneg
      simpa only [neg_one_smul] using (show HasDerivAt γ_back ((-1 : ℝ) • V_ext (γ_back τ)) τ from h1)
    -- Strict inward lateral derivative whenever `γ_back τ ∈ K_strip` and `‖spatialPart4 (γ_back τ)‖ = -(γ_back τ) 0`:
    have hVobs_props : ∀ p ∈ shrinkingCone4 R,
        let v : Fin 4 → ℝ := fun μ => rescaledAdmObserver4 g4 p μ
        v 0 = 1 ∧
        dotProduct v ((g4 p).mulVec v) ≤ 0 ∧
        dev.pullbackTimePairing Φ p v < 0 := by
      intro p hp
      have hp_adm : p ∈ U_adm := hcone_sub_adm hp
      have hn_p : 0 < admLapse4 g4 p := (hpt_adm p hp_adm).1
      have hv_eq : (fun μ => rescaledAdmObserver4 g4 p μ) =
          admLapse4 g4 p • admObserverVec4 g4 p :=
        funext fun μ => rescaledAdmObserver4_apply g4 p μ
      refine ⟨rescaledAdmObserver4_zero hn_p, ?_, ?_⟩
      · rw [hv_eq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          (hpt_adm p hp_adm).2.1]
        nlinarith [hn_p]
      · dsimp only
        have hfn : (fun μ => rescaledAdmObserver4 g4 p μ) =
            fun μ => admLapse4 g4 p * admObserverVec4 g4 p μ :=
          funext fun μ => rescaledAdmObserver4_apply g4 p μ
        rw [hfn, pullbackTimePairing_smul]
        exact mul_neg_of_pos_of_neg hn_p (W.t_future_increasing p hp)
    have hlat_deriv_neg : ∀ τ : ℝ, γ_back τ ∈ K_strip →
        ‖spatialPart4 (γ_back τ)‖ = -(γ_back τ) 0 →
        ∃ d : ℝ, d < 0 ∧
          HasDerivAt (fun r => (γ_back r) 0 + ‖spatialPart4 (γ_back r)‖) d τ := by
      intro τ hmem hlat
      let p := γ_back τ
      have hp_cone : p ∈ shrinkingCone4 R := hK_sub_cone hmem
      have hp_Ueq : p ∈ U_eq := hK_Ueq hmem
      obtain ⟨hv0, hv_cas, _⟩ := hVobs_props p hp_cone
      obtain ⟨hsp_ne, hout_pos⟩ :=
        strict_lateral_outflow_of_zero_pos dev W hp_cone hlat hv_cas (by dsimp only at hv0; linarith)
      have hd_μ : ∀ μ : Fin 4,
          HasDerivAt (fun r => (γ_back r) μ) (- rescaledAdmObserver4 g4 p μ) τ := by
        intro μ
        have h1 := (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt τ (hγ_d τ)
        have h2 : (coordCLM4 μ) (- V_ext p) = - rescaledAdmObserver4 g4 p μ := by
          rw [map_neg, hVext_eq p hp_Ueq]; rfl
        rwa [h2] at h1
      have hd_lat := hasDerivAt_lateral_func4 hd_μ hsp_ne
      refine ⟨_, ?_, hd_lat⟩
      have hsum_neg : - rescaledAdmObserver4 g4 p 0 +
          ∑ i : Fin 3, (spatialPart4 p i / ‖spatialPart4 p‖) * (- rescaledAdmObserver4 g4 p (spatialIdx4 i)) =
          - (rescaledAdmObserver4 g4 p 0 +
              ∑ i : Fin 3, (spatialPart4 p i / ‖spatialPart4 p‖) * rescaledAdmObserver4 g4 p (spatialIdx4 i)) := by
        simp only [Fin.sum_univ_three]; ring
      linarith [hout_pos, hsum_neg]
    -- Show `γ_back τ ∈ K_strip` for all `τ ∈ Icc 0 L₀` and `‖spatialPart4 (γ_back τ)‖ < -(γ_back τ) 0` for `τ ∈ Ioc 0 L₀`.
    let S_adm : Set ℝ := {τ ∈ Icc 0 L₀ | ∀ r ∈ Icc 0 τ, γ_back r ∈ K_strip}
    have h0_S : (0 : ℝ) ∈ S_adm :=
      ⟨⟨le_rfl, hL₀_pos.le⟩, fun r hr => by
        rw [le_antisymm hr.2 hr.1, hγ0]
        exact ⟨hq₀.1, le_rfl, hq₀.2.2⟩⟩
    have hS_bdd : BddAbove S_adm := ⟨L₀, fun _ h => h.1.2⟩
    let τ_star : ℝ := sSup S_adm
    have hτ_ge0 : 0 ≤ τ_star := le_csSup hS_bdd h0_S
    have hτ_leL : τ_star ≤ L₀ := csSup_le ⟨0, h0_S⟩ fun _ h => h.1.2
    have hmem_upto : ∀ r ∈ Icc 0 τ_star, γ_back r ∈ K_strip := by
      intro r hr
      by_cases hr_lt : r < τ_star
      · obtain ⟨τ₁, hτ₁_S, hr_lt₁⟩ := exists_lt_of_lt_csSup ⟨0, h0_S⟩ hr_lt
        exact hτ₁_S.2 r ⟨hr.1, hr_lt₁.le⟩
      · have hr_eq : r = τ_star := le_antisymm hr.2 (not_lt.mp hr_lt)
        by_cases hτ0 : r = 0
        · rw [hτ0, hγ0]; exact ⟨hq₀.1, le_rfl, hq₀.2.2⟩
        · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hτ0)
          have hcl : IsClosed K_strip := hK_comp.isClosed
          have htend_r : Tendsto γ_back (𝓝[<] r) (nhds (γ_back r)) :=
            (hγ_cd.continuous.continuousAt (x := r)).tendsto.mono_left nhdsWithin_le_nhds
          refine hcl.mem_of_tendsto htend_r ?_
          filter_upwards [Ioo_mem_nhdsLT hr_pos] with u hu
          have hu_lt : u < τ_star := hr_eq ▸ hu.2
          obtain ⟨τ₁, hτ₁_S, hu_lt₁⟩ := exists_lt_of_lt_csSup ⟨0, h0_S⟩ hu_lt
          exact hτ₁_S.2 u ⟨hu.1.le, hu_lt₁.le⟩
    -- Coordinate `0` identity `(γ_back r) 0 = q₀ 0 - r` on `Icc 0 τ_star`:
    have h0_eq : ∀ r ∈ Icc 0 τ_star, (γ_back r) 0 = q₀ 0 - r := by
      intro r hr
      let f0 : ℝ → ℝ := fun u => (γ_back u) 0 + u
      have hf0_cont : ContinuousOn f0 (Icc 0 r) :=
        (((coordCLM4 0).continuous.comp hγ_cd.continuous).add continuous_id).continuousOn
      have hf0_d : ∀ u ∈ Ioo 0 r, HasDerivAt f0 0 u := by
        intro u hu
        have hu_mem : γ_back u ∈ K_strip := hmem_upto u ⟨hu.1.le, le_trans hu.2.le hr.2⟩
        have hu_Ueq : γ_back u ∈ U_eq := hK_Ueq hu_mem
        have hu_adm : γ_back u ∈ U_adm := hUeq_adm hu_Ueq
        have hd1 := ((coordCLM4 0).hasFDerivAt.comp_hasDerivAt u (hγ_d u)).add (hasDerivAt_id' u)
        have hval : (coordCLM4 0) (- V_ext (γ_back u)) + 1 = 0 := by
          rw [map_neg, hVext_eq _ hu_Ueq]
          change - rescaledAdmObserver4 g4 (γ_back u) 0 + 1 = 0
          rw [rescaledAdmObserver4_zero (hpt_adm _ hu_adm).1]; ring
        rwa [hval] at hd1
      have hconst := eq_endpoints_of_hasDerivAt_zero hr.1 hf0_cont hf0_d
      dsimp only [f0] at hconst
      rw [hγ0, add_zero] at hconst
      linarith
    -- First show `0 < τ_star`:
    have hτ_pos : 0 < τ_star := by
      by_contra hnot_pos
      have hτ0 : τ_star = 0 := le_antisymm (not_lt.mp hnot_pos) hτ_ge0
      have hq₀_Ueq : q₀ ∈ U_eq := hK_Ueq ⟨hq₀.1, le_rfl, hq₀.2.2⟩
      have hev_Ueq : ∀ᶠ r : ℝ in nhds (0 : ℝ), γ_back r ∈ U_eq :=
        hγ_cd.continuous.continuousAt.tendsto (hUeq_open.mem_nhds (by rwa [hγ0]))
      have hev_lat : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (γ_back r) 0 + ‖spatialPart4 (γ_back r)‖ < 0 := by
        rcases lt_or_eq_of_le hq₀.2.2 with hstrict | hlat0
        · have hc : ContinuousAt (fun r => (γ_back r) 0 + ‖spatialPart4 (γ_back r)‖) 0 :=
            (((coordCLM4 0).continuous.comp hγ_cd.continuous).add
              (continuous_spatialPart4.norm.comp hγ_cd.continuous)).continuousAt
          have hv0 : (γ_back 0) 0 + ‖spatialPart4 (γ_back 0)‖ < 0 := by rw [hγ0]; linarith
          exact (hc.eventually ((isOpen_gt' (0 : ℝ)).mem_nhds hv0)).filter_mono nhdsWithin_le_nhds
        · have h0_K : γ_back 0 ∈ K_strip := by
            rw [hγ0]; exact ⟨hq₀.1, le_rfl, hq₀.2.2⟩
          obtain ⟨d, hd_neg, hd_at⟩ :=
            hlat_deriv_neg 0 h0_K (by rwa [hγ0])
          have hsl := hd_at.tendsto_slope_zero_right
          have hev_sl := hsl.eventually ((isOpen_gt' (0 : ℝ)).mem_nhds hd_neg)
          filter_upwards [hev_sl, self_mem_nhdsWithin] with r hr hr_pos
          change r⁻¹ • (((γ_back (0 + r)) 0 + ‖spatialPart4 (γ_back (0 + r))‖) -
            ((γ_back 0) 0 + ‖spatialPart4 (γ_back 0)‖)) < 0 at hr
          rw [zero_add, hγ0, hlat0, add_neg_cancel, sub_zero, smul_eq_mul] at hr
          nlinarith [inv_pos.mpr hr_pos, hr]
      rw [eventually_nhdsWithin_iff] at hev_lat
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_Ueq.and hev_lat)
      let τ₁ : ℝ := min (L₀ / 2) (δ / 2)
      have hτ₁_pos : 0 < τ₁ := lt_min (half_pos hL₀_pos) (half_pos hδ_pos)
      have hτ₁_S : τ₁ ∈ S_adm := by
        refine ⟨⟨hτ₁_pos.le, le_trans (min_le_left _ _) (by linarith)⟩, fun r hr => ?_⟩
        by_cases hr0 : r = 0
        · subst hr0
          have hq0_K : q₀ ∈ K_strip := ⟨hq₀.1, le_rfl, hq₀.2.2⟩
          rwa [hγ0]
        · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
          have hr_lt_δ : r < δ :=
            lt_of_le_of_lt hr.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos))
          have h0_eq_r : (γ_back r) 0 = q₀ 0 - r := by
            let f0 : ℝ → ℝ := fun u => (γ_back u) 0 + u
            have hf0_cont : ContinuousOn f0 (Icc 0 r) :=
              (((coordCLM4 0).continuous.comp hγ_cd.continuous).add continuous_id).continuousOn
            have hf0_d : ∀ u ∈ Ioo 0 r, HasDerivAt f0 0 u := by
              intro u hu
              have hu_d : dist u 0 < δ := by
                rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact lt_trans hu.2 hr_lt_δ
              have hu_Ueq : γ_back u ∈ U_eq := (hδ hu_d).1
              have hd1 := ((coordCLM4 0).hasFDerivAt.comp_hasDerivAt u (hγ_d u)).add (hasDerivAt_id' u)
              have hval : (coordCLM4 0) (- V_ext (γ_back u)) + 1 = 0 := by
                rw [map_neg, hVext_eq _ hu_Ueq]
                change - rescaledAdmObserver4 g4 (γ_back u) 0 + 1 = 0
                rw [rescaledAdmObserver4_zero (hpt_adm _ (hUeq_adm hu_Ueq)).1]; ring
              rwa [hval] at hd1
            have hconst := eq_endpoints_of_hasDerivAt_zero hr.1 hf0_cont hf0_d
            dsimp only [f0] at hconst
            rw [hγ0, add_zero] at hconst; linarith
          have hr_d : dist r 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt_δ
          have hlat_r : (γ_back r) 0 + ‖spatialPart4 (γ_back r)‖ < 0 := (hδ hr_d).2 hr_pos
          have hr_le_L : r ≤ L₀ := le_trans hr.2 (le_trans (min_le_left _ _) (by linarith))
          exact ⟨by rw [h0_eq_r]; dsimp only [L₀] at hr_le_L; linarith,
                 by rw [h0_eq_r]; linarith,
                 by linarith [hlat_r]⟩
      have hle := le_csSup hS_bdd hτ₁_S
      linarith [hτ0, hτ₁_pos, hle]
    -- Next show strict interior `‖spatialPart4 (γ_back r)‖ < -(γ_back r) 0` for all `r ∈ Ioc 0 τ_star`:
    have hlat_strict : ∀ r ∈ Ioc 0 τ_star, ‖spatialPart4 (γ_back r)‖ < -(γ_back r) 0 := by
      intro r hr
      have hrm := hmem_upto r ⟨hr.1.le, hr.2⟩
      rcases lt_or_eq_of_le hrm.2.2 with hlt | heq_lat
      · exact hlt
      · obtain ⟨d, hd_neg, hd_at⟩ := hlat_deriv_neg r hrm heq_lat
        have hsl := hd_at.tendsto_slope_zero_left
        have hev := hsl.eventually ((isOpen_gt' (0 : ℝ)).mem_nhds hd_neg)
        rw [eventually_nhdsWithin_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        let h : ℝ := - min (r / 2) (δ / 2)
        have hh_neg : h < 0 := neg_neg_of_pos (lt_min (half_pos hr.1) (half_pos hδ_pos))
        have hh_d : dist h 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg hh_neg]
          dsimp only [h]; rw [neg_neg]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
        have hslope_neg := hδ hh_d hh_neg
        change h⁻¹ • (((γ_back (r + h)) 0 + ‖spatialPart4 (γ_back (r + h))‖) -
          ((γ_back r) 0 + ‖spatialPart4 (γ_back r)‖)) < 0 at hslope_neg
        rw [heq_lat, add_neg_cancel, sub_zero, smul_eq_mul] at hslope_neg
        have hrh_mem : r + h ∈ Icc 0 τ_star := by
          have h1 : -h ≤ r / 2 := by dsimp only [h]; rw [neg_neg]; exact min_le_left _ _
          exact ⟨by linarith [hr.1, h1], by linarith [hr.2, hh_neg]⟩
        have hrh_le : (γ_back (r + h)) 0 + ‖spatialPart4 (γ_back (r + h))‖ ≤ 0 := by
          linarith [(hmem_upto (r + h) hrh_mem).2.2]
        have hinv_neg : h⁻¹ < 0 := inv_lt_zero.mpr hh_neg
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hinv_neg.le hrh_le, hslope_neg]
    -- Show `τ_star = L₀`:
    have hτ_eq_L : τ_star = L₀ := by
      by_contra hne_L
      have hτ_lt_L : τ_star < L₀ := lt_of_le_of_ne hτ_leL hne_L
      have hstrict_τ : (γ_back τ_star) 0 + ‖spatialPart4 (γ_back τ_star)‖ < 0 := by
        linarith [hlat_strict τ_star ⟨hτ_pos, le_rfl⟩]
      have hp_Ueq : γ_back τ_star ∈ U_eq := hK_Ueq (hmem_upto τ_star ⟨hτ_pos.le, le_rfl⟩)
      have hev1 : ∀ᶠ u : ℝ in nhds τ_star, γ_back u ∈ U_eq :=
        hγ_cd.continuous.continuousAt.tendsto (hUeq_open.mem_nhds hp_Ueq)
      have hev2 : ∀ᶠ u : ℝ in nhds τ_star, (γ_back u) 0 + ‖spatialPart4 (γ_back u)‖ < 0 :=
        (((coordCLM4 0).continuous.comp hγ_cd.continuous).add
          (continuous_spatialPart4.norm.comp hγ_cd.continuous)).continuousAt.eventually
            ((isOpen_gt' (0 : ℝ)).mem_nhds hstrict_τ)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
      let τ₂ : ℝ := min L₀ (τ_star + δ / 2)
      have hτ_lt₂ : τ_star < τ₂ := lt_min hτ_lt_L (by linarith)
      have hτ₂_S : τ₂ ∈ S_adm := by
        refine ⟨⟨le_trans hτ_pos.le hτ_lt₂.le, min_le_left _ _⟩, fun r hr => ?_⟩
        by_cases hr_le : r ≤ τ_star
        · exact hmem_upto r ⟨hr.1, hr_le⟩
        · have hτ_lt_r : τ_star < r := not_le.mp hr_le
          have hr_lt_δ : r - τ_star < δ := by
            have h1 : r ≤ τ_star + δ / 2 := le_trans hr.2 (min_le_right _ _)
            linarith
          have h0_r : (γ_back r) 0 = q₀ 0 - r := by
            let f0 : ℝ → ℝ := fun u => (γ_back u) 0 + u
            have hf0_cont : ContinuousOn f0 (Icc τ_star r) :=
              (((coordCLM4 0).continuous.comp hγ_cd.continuous).add continuous_id).continuousOn
            have hf0_d : ∀ u ∈ Ioo τ_star r, HasDerivAt f0 0 u := by
              intro u hu
              have hu_d : dist u τ_star < δ := by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
                exact lt_trans (by linarith [hu.2]) hr_lt_δ
              have hu_Ueq : γ_back u ∈ U_eq := (hδ hu_d).1
              have hd1 := ((coordCLM4 0).hasFDerivAt.comp_hasDerivAt u (hγ_d u)).add (hasDerivAt_id' u)
              have hval : (coordCLM4 0) (- V_ext (γ_back u)) + 1 = 0 := by
                rw [map_neg, hVext_eq _ hu_Ueq]
                change - rescaledAdmObserver4 g4 (γ_back u) 0 + 1 = 0
                rw [rescaledAdmObserver4_zero (hpt_adm _ (hUeq_adm hu_Ueq)).1]; ring
              rwa [hval] at hd1
            have hconst := eq_endpoints_of_hasDerivAt_zero hτ_lt_r.le hf0_cont hf0_d
            dsimp only [f0] at hconst
            have h0_τ := h0_eq τ_star ⟨hτ_pos.le, le_rfl⟩
            linarith
          have hr_d : dist r τ_star < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ_lt_r)]; exact hr_lt_δ
          have hlat_r : (γ_back r) 0 + ‖spatialPart4 (γ_back r)‖ < 0 := (hδ hr_d).2
          have hr_le_L : r ≤ L₀ := le_trans hr.2 (min_le_left _ _)
          exact ⟨by rw [h0_r]; dsimp only [L₀] at hr_le_L; linarith,
                 by rw [h0_r]; linarith [hτ_pos, hτ_lt_r],
                 by linarith [hlat_r]⟩
      have hle := le_csSup hS_bdd hτ₂_S
      linarith
    -- Construct the forward curve `c(s) := γ_back (q₀ 0 - s)` on `[-R, q₀ 0]`:
    let b_pt : SpacetimePt4 := γ_back L₀
    have hb_0 : b_pt 0 = -R := by
      dsimp only [b_pt]
      rw [h0_eq L₀ ⟨hL₀_pos.le, by rw [hτ_eq_L]⟩]
      dsimp only [L₀]; ring
    have hb_sp : ‖spatialPart4 b_pt‖ < R := by
      have h1 := hlat_strict L₀ ⟨hL₀_pos, by rw [hτ_eq_L]⟩
      change ‖spatialPart4 b_pt‖ < -b_pt 0 at h1
      rwa [hb_0, neg_neg] at h1
    have hb_base : b_pt ∈ coneBaseMargin4 R W.δ_base :=
      ⟨hb_0, le_trans hb_sp.le (by linarith [W.δ_base_pos])⟩
    let c_fwd : ℝ → SpacetimePt4 := fun s => γ_back (q₀ 0 - s)
    have hc_cd : ContDiff ℝ (⊤ : ℕ∞) c_fwd :=
      hγ_cd.comp (contDiff_const.sub contDiff_id)
    have hc_mem : ∀ s ∈ Icc (-R) (q₀ 0), c_fwd s ∈ K_strip := by
      intro s hs
      refine hmem_upto (q₀ 0 - s) ⟨by linarith [hs.2], ?_⟩
      rw [hτ_eq_L]; dsimp only [L₀]; linarith [hs.1]
    have hc_tgt : ∀ s ∈ Icc (-R) (q₀ 0), c_fwd s ∈ W.chart.target :=
      fun s hs => W.cone_subset_target (hK_sub_cone (hc_mem s hs))
    let γ_M : ℝ → M := fun s => W.chart.symm (c_fwd s)
    have hγM_maps : MapsTo γ_M (Icc (-R) (q₀ 0)) W.chart.source :=
      fun s hs => W.chart.map_target (hc_tgt s hs)
    have he_comp_eq : EqOn (W.chart ∘ γ_M) c_fwd (Icc (-R) (q₀ 0)) :=
      fun s hs => W.chart.right_inv (hc_tgt s hs)
    have he_comp_cd : ContDiffOn ℝ 1 (W.chart ∘ γ_M) (Icc (-R) (q₀ 0)) :=
      ((hc_cd.of_le (by simp)).contDiffOn).congr he_comp_eq
    have hseg : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec (-R) (q₀ 0) γ_M := by
      refine isFutureCausalSegment_of_c1_compatible dev W.compatible_chart hgt_R.le hγM_maps
        he_comp_cd fun s hs => ?_
      have hs_ic : s ∈ Icc (-R) (q₀ 0) := Ioo_subset_Icc_self hs
      have hcs_K : c_fwd s ∈ K_strip := hc_mem s hs_ic
      have hcs_cone : c_fwd s ∈ shrinkingCone4 R := hK_sub_cone hcs_K
      have hcs_Ueq : c_fwd s ∈ U_eq := hK_Ueq hcs_K
      have hcs_tgt : c_fwd s ∈ W.chart.target := hc_tgt s hs_ic
      have hev_c : W.chart ∘ γ_M =ᶠ[nhds s] c_fwd := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact he_comp_eq (Ioo_subset_Icc_self hr)
      have hdrv_eq : ∀ α : Fin 4,
          deriv (fun r => W.chart (γ_M r) α) s = rescaledAdmObserver4 g4 (c_fwd s) α := by
        intro α
        have hev_α : (fun r => W.chart (γ_M r) α) =ᶠ[nhds s] (fun r => c_fwd r α) :=
          hev_c.fun_comp fun q => q α
        rw [hev_α.deriv_eq]
        have hd1 : HasDerivAt c_fwd (V_ext (c_fwd s)) s := by
          have hsub_d : HasDerivAt (fun r : ℝ => q₀ 0 - r) (-1) s := by
            have h0 := (hasDerivAt_const s (q₀ 0)).sub (hasDerivAt_id' s)
            exact h0.congr_deriv (by ring)
          have h1 := (hγ_d (q₀ 0 - s)).scomp s hsub_d
          simpa only [neg_one_smul, neg_neg] using
            (show HasDerivAt c_fwd ((-1 : ℝ) • (- V_ext (c_fwd s))) s from h1)
        have hd2 := (coordCLM4 α).hasFDerivAt.comp_hasDerivAt s hd1
        have hval : (coordCLM4 α) (V_ext (c_fwd s)) = rescaledAdmObserver4 g4 (c_fwd s) α := by
          rw [hVext_eq _ hcs_Ueq]; rfl
        rw [hval] at hd2
        exact hd2.deriv
      have hΦ_ev : W.chart.symm =ᶠ[nhds (c_fwd s)] Φ := by
        filter_upwards [W.chart.open_target.mem_nhds hcs_tgt] with y hy
        exact (W.eq_symm_on_target y hy).symm
      obtain ⟨hpm_eq, hpt_eq⟩ := pullbackMetric_and_timePairing_congr_nhds dev hΦ_ev
      have hcs_eq : W.chart (γ_M s) = c_fwd s := he_comp_eq hs_ic
      obtain ⟨_, hv_cas, hv_tp⟩ := hVobs_props (c_fwd s) hcs_cone
      dsimp only
      have hv_fun : (fun α => deriv (fun r => W.chart (γ_M r) α) s) =
          (fun α => rescaledAdmObserver4 g4 (c_fwd s) α) := funext hdrv_eq
      rw [hv_fun, hcs_eq, hpm_eq, hpt_eq]
      exact ⟨hv_cas, hv_tp⟩
    refine ⟨b_pt, hb_base, hb_0, hb_sp, -R, q₀ 0, γ_M, hgt_R, hseg, ?_, ?_⟩
    · dsimp only [γ_M, c_fwd]
      have h1 : q₀ 0 - (-R) = L₀ := by dsimp only [L₀]; ring
      rw [h1, ← W.eq_symm_on_target b_pt (W.base_subset_target hb_base)]
    · dsimp only [γ_M, c_fwd]
      rw [sub_self, hγ0, ← W.eq_symm_on_target q₀ (W.cone_subset_target hq₀)]
  refine ⟨hshoot, fun q hq => ?_⟩
  rcases lt_or_eq_of_le hq.1 with hgt_R | heq_R
  · obtain ⟨b, hb_base, _, _, hcurve⟩ := hshoot q hq hgt_R
    exact inCausalFutureOfSet4_of_hasFutureCausalCurve4 (W.base_in_causal_future b hb_base) hcurve
  · refine W.base_in_causal_future q ⟨heq_R.symm, ?_⟩
    have h1 : ‖spatialPart4 q‖ ≤ R := by linarith [hq.2.2, heq_R]
    linarith [h1, W.δ_base_pos]

/-- Chart characterization and openness of `Φ '' fullOpenCone4 a` (`0 < a ≤ R`) in `M`. -/
lemma window_image_fullOpenCone4_eq_and_isOpen {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ a : ℝ} (ha_le : a ≤ R)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) :
    fullOpenCone4 a ⊆ shrinkingCone4 R ∧
    Φ '' fullOpenCone4 a = W.chart.source ∩ W.chart ⁻¹' fullOpenCone4 a ∧
    IsOpen (Φ '' fullOpenCone4 a) := by
  have hsub : fullOpenCone4 a ⊆ shrinkingCone4 R := fun q hq =>
    ⟨by linarith [hq.1, ha_le], hq.2.1, hq.2.2.le⟩
  have heq : Φ '' fullOpenCone4 a = W.chart.source ∩ W.chart ⁻¹' fullOpenCone4 a := by
    ext m
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq_tgt : q ∈ W.chart.target := W.cone_subset_target (hsub hq)
      rw [W.eq_symm_on_target q hq_tgt]
      exact ⟨W.chart.map_target hq_tgt, by simpa only [mem_preimage, W.chart.right_inv hq_tgt] using hq⟩
    · rintro ⟨hm_src, hm_pre⟩
      have hq_tgt : W.chart m ∈ W.chart.target := W.chart.map_source hm_src
      refine ⟨W.chart m, hm_pre, ?_⟩
      rw [W.eq_symm_on_target (W.chart m) hq_tgt, W.chart.left_inv hm_src]
  refine ⟨hsub, heq, ?_⟩
  rw [heq]
  exact W.chart.continuousOn.isOpen_inter_preimage W.chart.open_source (isOpen_fullOpenCone4 a)

/-- **Cone Past-Trapping in `M`**:
On any `StrictlyOutflowingWindow4 dev R Λ Φ` (`0 < R`), if `γ : [a, b] → M` is a future-directed
causal segment whose future endpoint `γ b` lies in `Φ '' fullOpenCone4 R`, then either the entire
segment `γ '' Icc a b` stays inside `Φ '' fullOpenCone4 R`, or there exists a first entry time
`s_star ∈ Ico a b` across the base `t = -R` (`γ s_star = Φ q_star` with `q_star ∈ coneBaseMargin4 R W.δ_base`
and `q_star 0 = -R`, while `γ s ∈ Φ '' fullOpenCone4 R` for all `s ∈ Ioc s_star b`). -/
theorem cone_past_trapping_in_M {M : Type*} [TopologicalSpace M] [T2Space M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (_hR : 0 < R)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    {a b : ℝ} {γ : ℝ → M}
    (hγ : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ)
    (hγb : γ b ∈ Φ '' fullOpenCone4 R) :
    (∀ s ∈ Icc a b, γ s ∈ Φ '' fullOpenCone4 R) ∨
    ∃ s_star ∈ Ico a b,
      (∀ s ∈ Ioc s_star b, γ s ∈ Φ '' fullOpenCone4 R) ∧
      ∃ q_star ∈ coneBaseMargin4 R W.δ_base, q_star 0 = -R ∧ γ s_star = Φ q_star := by
  by_cases hall : ∀ s ∈ Icc a b, γ s ∈ Φ '' fullOpenCone4 R
  · exact Or.inl hall
  · right
    let g4 := dev.pullbackMetric Φ
    obtain ⟨hfull_sub, himg_eq, himg_open⟩ :=
      window_image_fullOpenCone4_eq_and_isOpen le_rfl W.toShrinkingVacuumEndWindow4
    have hab_lt : a < b := by
      refine lt_of_le_of_ne hγ.le_ab ?_
      intro heq
      subst heq
      exact hall fun s hs => by rw [le_antisymm hs.2 hs.1]; exact hγb
    let S_stay : Set ℝ := {s ∈ Icc a b | ∀ τ ∈ Icc s b, γ τ ∈ Φ '' fullOpenCone4 R}
    have hb_S : b ∈ S_stay :=
      ⟨⟨hγ.le_ab, le_rfl⟩, fun τ hτ => by rw [le_antisymm hτ.2 hτ.1]; exact hγb⟩
    have hS_bdd : BddBelow S_stay := ⟨a, fun _ h => h.1.1⟩
    let s_star : ℝ := sInf S_stay
    have hs_ge_a : a ≤ s_star := le_csInf ⟨b, hb_S⟩ fun _ h => h.1.1
    have hs_lt_b : s_star < b := by
      have hnhds : Icc a b ∩ γ ⁻¹' (Φ '' fullOpenCone4 R) ∈ nhdsWithin b (Icc a b) :=
        inter_mem self_mem_nhdsWithin
          ((hγ.continuousOn b ⟨hγ.le_ab, le_rfl⟩).eventually (himg_open.mem_nhds hγb))
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
      let s₁ : ℝ := max a (b - δ / 2)
      have hs₁_lt_b : s₁ < b := max_lt hab_lt (by linarith)
      have hs₁_S : s₁ ∈ S_stay := by
        refine ⟨⟨le_max_left _ _, hs₁_lt_b.le⟩, fun τ hτ => ?_⟩
        refine (hδ_sub ⟨?_, le_trans (le_max_left _ _) hτ.1, hτ.2⟩).2
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : b - δ / 2 ≤ s₁ := le_max_right _ _
        exact ⟨by linarith [hτ.1, h1, hδ_pos], by linarith [hτ.2, hδ_pos]⟩
      exact lt_of_le_of_lt (csInf_le hS_bdd hs₁_S) hs₁_lt_b
    have hstay_gt : ∀ s ∈ Ioc s_star b, γ s ∈ Φ '' fullOpenCone4 R := by
      intro s hs
      obtain ⟨s₁, hs₁_S, hs₁_lt⟩ := exists_lt_of_csInf_lt ⟨b, hb_S⟩ hs.1
      exact hs₁_S.2 s ⟨hs₁_lt.le, hs.2⟩
    let c : ℝ → SpacetimePt4 := W.chart ∘ γ
    -- Monotonicity `c s₁ 0 ≤ c b 0` for all `s₁ ∈ Ioc s_star b`:
    have hc0_le_end : ∀ s₁ ∈ Ioc s_star b, c s₁ 0 ≤ c b 0 := by
      intro s₁ hs₁
      have hmaps₁ : MapsTo γ (Icc s₁ b) W.chart.source := by
        intro τ hτ
        have hmem := hstay_gt τ ⟨lt_of_lt_of_le hs₁.1 hτ.1, hτ.2⟩
        rw [himg_eq] at hmem
        exact hmem.1
      obtain ⟨⟨K₁, hlip₁⟩, hcas₁⟩ :=
        compatible_chart_props_of_isFutureCausalSegment dev W.compatible_chart hγ
          (le_trans hs_ge_a hs₁.1.le) hs₁.2 le_rfl hmaps₁
      obtain ⟨hdiff_ae, hftc₁⟩ := lipschitzOnWith_spacetimePt4_ftc hs₁.2 hlip₁
      have hpos_ae : ∀ᵐ τ : ℝ ∂volume, τ ∈ Ioo s₁ b → 0 ≤ deriv (fun r => c r 0) τ := by
        filter_upwards [hcas₁, hdiff_ae] with τ hcas_τ _ hτ_ioo
        obtain ⟨hq_cas, htp_cas⟩ := hcas_τ hτ_ioo
        have hcτ_full : c τ ∈ fullOpenCone4 R := by
          have hmem := hstay_gt τ ⟨lt_trans hs₁.1 hτ_ioo.1, hτ_ioo.2.le⟩
          rw [himg_eq] at hmem
          exact hmem.2
        have hcτ_cone : c τ ∈ shrinkingCone4 R := hfull_sub hcτ_full
        have hcτ_tgt : c τ ∈ W.chart.target := W.cone_subset_target hcτ_cone
        have hΦ_ev : W.chart.symm =ᶠ[nhds (c τ)] Φ := by
          filter_upwards [W.chart.open_target.mem_nhds hcτ_tgt] with y hy
          exact (W.eq_symm_on_target y hy).symm
        obtain ⟨hpm_eq, hpt_eq⟩ := pullbackMetric_and_timePairing_congr_nhds dev hΦ_ev
        change _ ≤ 0 at hq_cas
        change dev.pullbackTimePairing W.chart.symm (c τ) _ < 0 at htp_cas
        rw [show W.chart (γ τ) = c τ from rfl, hpm_eq] at hq_cas
        rw [hpt_eq] at htp_cas
        have hpos0 := (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
          W.chart.open_target Subset.rfl W.eq_symm_on_target hcτ_tgt
          (W.spatial_posDef (c τ) hcτ_cone) (W.t_future_increasing (c τ) hcτ_cone) hq_cas).mp htp_cas
        exact hpos0.le
      have hint_nn : 0 ≤ ∫ τ in s₁..b, deriv (fun r => c r 0) τ := by
        rw [intervalIntegral.integral_of_le hs₁.2]
        refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
        have hne_b : ∀ᵐ τ : ℝ ∂volume, τ ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hpos_ae, hne_b] with τ hpos hneb hτ_ioc
        exact hpos ⟨hτ_ioc.1, lt_of_le_of_ne hτ_ioc.2 hneb⟩
      have heq_ftc := (hftc₁ 0).2
      linarith [hint_nn, heq_ftc]
    -- Compactness of `K_end` gives `γ s_star = Φ q_star` for some `q_star ∈ K_end`:
    have hcb_full : c b ∈ fullOpenCone4 R := by
      have hm := hγb; rw [himg_eq] at hm; exact hm.2
    let K_end : Set SpacetimePt4 :=
      {q : SpacetimePt4 | -R ≤ q 0 ∧ q 0 ≤ c b 0 ∧ ‖spatialPart4 q‖ ≤ -q 0}
    have hK_comp : IsCompact K_end := isCompact_truncated_shrinkingCone4 R (c b 0)
    have hK_sub_cone : K_end ⊆ shrinkingCone4 R := fun q hq =>
      ⟨hq.1, lt_of_le_of_lt hq.2.1 hcb_full.2.1, hq.2.2⟩
    have hΦ_cont_K : ContinuousOn Φ K_end :=
      (W.chart.continuousOn_symm.mono (hK_sub_cone.trans W.cone_subset_target)).congr
        fun q hq => W.eq_symm_on_target q (W.cone_subset_target (hK_sub_cone hq))
    have hΦK_closed : IsClosed (Φ '' K_end) := (hK_comp.image_of_continuousOn hΦ_cont_K).isClosed
    have hγ_tend : Tendsto γ (𝓝[>] s_star) (nhds (γ s_star)) := by
      have hc_ab : Tendsto γ (nhdsWithin s_star (Icc a b)) (nhds (γ s_star)) :=
        hγ.continuousOn s_star ⟨hs_ge_a, hs_lt_b.le⟩
      have hle : 𝓝[>] s_star ≤ nhdsWithin s_star (Icc a b) :=
        nhdsWithin_le_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsGT hs_lt_b] with u hu
          exact ⟨le_trans hs_ge_a hu.1.le, hu.2.le⟩)
      exact hc_ab.mono_left hle
    have hγ_s_mem : γ s_star ∈ Φ '' K_end := by
      refine hΦK_closed.mem_of_tendsto hγ_tend ?_
      filter_upwards [Ioo_mem_nhdsGT hs_lt_b] with u hu
      have hm := hstay_gt u ⟨hu.1, hu.2.le⟩
      rw [himg_eq] at hm
      have hcu_K : c u ∈ K_end :=
        ⟨hm.2.1.le, hc0_le_end u ⟨hu.1, hu.2.le⟩, hm.2.2.2.le⟩
      refine ⟨c u, hcu_K, ?_⟩
      have hcu_tgt : c u ∈ W.chart.target := W.cone_subset_target (hK_sub_cone hcu_K)
      rw [W.eq_symm_on_target (c u) hcu_tgt]
      exact W.chart.left_inv hm.1
    obtain ⟨q_star, hq_K, hΦ_eq_γ⟩ := hγ_s_mem
    have hγ_eq_Φ : γ s_star = Φ q_star := hΦ_eq_γ.symm
    have hq_cone : q_star ∈ shrinkingCone4 R := hK_sub_cone hq_K
    have hq_tgt : q_star ∈ W.chart.target := W.cone_subset_target hq_cone
    have hγs_src : γ s_star ∈ W.chart.source := by
      rw [hγ_eq_Φ, W.eq_symm_on_target q_star hq_tgt]
      exact W.chart.map_target hq_tgt
    have hcs_eq : c s_star = q_star := by
      dsimp only [c, Function.comp_apply]
      rw [hγ_eq_Φ, W.eq_symm_on_target q_star hq_tgt]
      exact W.chart.right_inv hq_tgt
    -- Show `q_star ∉ fullOpenCone4 R`:
    have hq_not_full : q_star ∉ fullOpenCone4 R := by
      intro hq_full
      have hγs_img : γ s_star ∈ Φ '' fullOpenCone4 R := hγ_eq_Φ ▸ mem_image_of_mem Φ hq_full
      rcases eq_or_lt_of_le hs_ge_a with heq_as | ha_lt_s
      · refine hall fun s hs => ?_
        rcases eq_or_lt_of_le (heq_as ▸ hs.1 : s_star ≤ s) with rfl | hgt
        · exact hγs_img
        · exact hstay_gt s ⟨hgt, hs.2⟩
      · have hnhds : Icc a b ∩ γ ⁻¹' (Φ '' fullOpenCone4 R) ∈ nhdsWithin s_star (Icc a b) :=
          inter_mem self_mem_nhdsWithin
            ((hγ.continuousOn s_star ⟨ha_lt_s.le, hs_lt_b.le⟩).eventually (himg_open.mem_nhds hγs_img))
        rw [Metric.mem_nhdsWithin_iff] at hnhds
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
        let s₀ : ℝ := max a (s_star - δ / 2)
        have hs₀_lt : s₀ < s_star := max_lt ha_lt_s (by linarith)
        have hs₀_S : s₀ ∈ S_stay := by
          refine ⟨⟨le_max_left _ _, le_trans hs₀_lt.le hs_lt_b.le⟩, fun τ hτ => ?_⟩
          rcases le_or_gt τ s_star with hτ_le | hτ_gt
          · refine (hδ_sub ⟨?_, le_trans (le_max_left _ _) hτ.1, le_trans hτ_le hs_lt_b.le⟩).2
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have h1 : s_star - δ / 2 ≤ s₀ := le_max_right _ _
            exact ⟨by linarith [hτ.1, h1, hδ_pos], by linarith [hτ_le, hδ_pos]⟩
          · exact hstay_gt τ ⟨hτ_gt, hτ.2⟩
        have hle := csInf_le hS_bdd hs₀_S
        linarith
    -- Exclude `-R < q_star 0 ∧ ‖spatialPart4 q_star‖ = -q_star 0` by uniform positive lateral derivative near `q_star`:
    have hq_base0 : q_star 0 = -R := by
      rcases lt_or_eq_of_le hq_K.1 with hgt_R | heq_R
      · exfalso
        have hlat_eq : ‖spatialPart4 q_star‖ = -q_star 0 := by
          rcases lt_or_eq_of_le hq_K.2.2 with hlt_sp | heq_sp
          · exact (hq_not_full ⟨hgt_R, hq_cone.2.1, hlt_sp⟩).elim
          · exact heq_sp
        have hsp_ne : spatialPart4 q_star ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hlat_eq; linarith [hq_cone.2.1, hlat_eq]
        obtain ⟨hUadm_open, hcone_sub_adm, _, hg4_cd, _, _, _⟩ :=
          windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
        have hq_adm : q_star ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 := hcone_sub_adm hq_cone
        let U₀ : Set SpacetimePt4 :=
          windowAdmOpen4 W.toShrinkingVacuumEndWindow4 ∩ {q : SpacetimePt4 | spatialPart4 q ≠ 0}
        have hU₀_open : IsOpen U₀ :=
          hUadm_open.inter (isOpen_ne_fun continuous_spatialPart4 continuous_const)
        have hq_U₀ : q_star ∈ U₀ := ⟨hq_adm, hsp_ne⟩
        let G_test : SpacetimePt4 × SpacetimePt4 → ℝ := fun p =>
          max (dotProduct (fun μ => p.2 μ) ((g4 p.1).mulVec (fun μ => p.2 μ)))
            (max (- p.2 0)
              (p.2 0 + ∑ i : Fin 3,
                (spatialPart4 p.1 i / ‖spatialPart4 p.1‖) * p.2 (spatialIdx4 i)))
        have hG_cont : ContinuousOn G_test (U₀ ×ˢ Set.univ) := by
          have hc1 : ContinuousOn
              (fun p : SpacetimePt4 × SpacetimePt4 =>
                dotProduct (fun μ => p.2 μ) ((g4 p.1).mulVec (fun μ => p.2 μ)))
              (U₀ ×ˢ Set.univ) := by
            dsimp only [dotProduct, Matrix.mulVec]
            exact continuousOn_finsetSum _ fun μ _ =>
              (((coordCLM4 μ).continuous.comp continuous_snd).continuousOn).mul
                (continuousOn_finsetSum _ fun ν _ =>
                  (((hg4_cd μ ν).continuousOn.comp continuousOn_fst fun p hp => hp.1.1)).mul
                    (((coordCLM4 ν).continuous.comp continuous_snd).continuousOn))
          have hc2 : ContinuousOn (fun p : SpacetimePt4 × SpacetimePt4 => - p.2 0)
              (U₀ ×ˢ Set.univ) :=
            ((coordCLM4 0).continuous.comp continuous_snd).neg.continuousOn
          have hc3 : ContinuousOn
              (fun p : SpacetimePt4 × SpacetimePt4 =>
                p.2 0 + ∑ i : Fin 3,
                  (spatialPart4 p.1 i / ‖spatialPart4 p.1‖) * p.2 (spatialIdx4 i))
              (U₀ ×ˢ Set.univ) := by
            refine (((coordCLM4 0).continuous.comp continuous_snd).continuousOn).add
              (continuousOn_finsetSum _ fun i _ => ?_)
            have hnum : ContinuousOn (fun p : SpacetimePt4 × SpacetimePt4 => spatialPart4 p.1 i)
                (U₀ ×ˢ Set.univ) :=
              (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp
                (continuous_spatialPart4.comp continuous_fst))).continuousOn
            have hden : ContinuousOn (fun p : SpacetimePt4 × SpacetimePt4 => ‖spatialPart4 p.1‖)
                (U₀ ×ˢ Set.univ) :=
              (continuous_spatialPart4.norm.comp continuous_fst).continuousOn
            exact (hnum.div hden fun p hp => norm_ne_zero_iff.mpr hp.1.2).mul
              (((coordCLM4 (spatialIdx4 i)).continuous.comp continuous_snd).continuousOn)
          exact hc1.sup (hc2.sup hc3)
        have hG_pos_at : ∀ V ∈ Metric.sphere (0 : SpacetimePt4) 1, 0 < G_test (q_star, V) := by
          intro V hV
          dsimp only [G_test]
          by_cases h1 : 0 < dotProduct (fun μ => V μ) ((g4 q_star).mulVec (fun μ => V μ))
          · exact lt_max_of_lt_left h1
          · by_cases h2 : V 0 < 0
            · exact lt_max_of_lt_right (lt_max_of_lt_left (neg_pos.mpr h2))
            · have hcas_V : dotProduct (fun μ => V μ) ((g4 q_star).mulVec (fun μ => V μ)) ≤ 0 :=
                not_lt.mp h1
              have hV0_nn : 0 ≤ V 0 := not_lt.mp h2
              have hV_ne : (fun μ : Fin 4 => V μ) ≠ 0 := by
                intro hzero
                have hV0 : V = 0 := by apply PiLp.ext; intro μ; exact congrFun hzero μ
                rw [Metric.mem_sphere, dist_zero_right, hV0, norm_zero] at hV
                norm_num at hV
              have hV0_ne : V 0 ≠ 0 :=
                causal_vec_zero_ne_zero_of_spatial_posDef (W.spatial_posDef q_star hq_cone)
                  hV_ne hcas_V
              have hV0_pos : 0 < V 0 := lt_of_le_of_ne hV0_nn (Ne.symm hV0_ne)
              obtain ⟨_, hout⟩ :=
                strict_lateral_outflow_of_zero_pos dev W hq_cone hlat_eq hcas_V hV0_pos
              exact lt_max_of_lt_right (lt_max_of_lt_right hout)
        -- Compactness of `sphere 0 1` gives an open ball `ball q_star δ_lat ⊆ U₀` where `G_test > 0`:
        have hopen_pos : ∀ V ∈ Metric.sphere (0 : SpacetimePt4) 1,
            ∃ r_V > 0, Metric.ball q_star r_V ⊆ U₀ ∧
              ∀ q ∈ Metric.ball q_star r_V, ∀ W' ∈ Metric.ball V r_V, 0 < G_test (q, W') := by
          intro V hV
          have hnhds_p : (U₀ ×ˢ Set.univ) ∈ nhds (q_star, V) :=
            prod_mem_nhds (hU₀_open.mem_nhds hq_U₀) univ_mem
          have hcont_at : ContinuousAt G_test (q_star, V) := hG_cont.continuousAt hnhds_p
          have hev_p := hcont_at.eventually ((isOpen_lt' (0 : ℝ)).mem_nhds (hG_pos_at V hV))
          obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hev_p
          obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hU₀_open q_star hq_U₀
          refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos,
            (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂, fun q hq W' hW' => ?_⟩
          refine hr₁ ?_
          rw [Prod.dist_eq]
          exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))
            (lt_of_lt_of_le (Metric.mem_ball.mp hW') (min_le_left _ _))
        choose r_V hrV_pos hrV_sub hrV_posG using fun V : Metric.sphere (0 : SpacetimePt4) 1 =>
          hopen_pos V.1 V.2
        obtain ⟨F_sph, hF_cov⟩ :=
          (isCompact_sphere (0 : SpacetimePt4) 1).elim_finite_subcover
            (fun V : Metric.sphere (0 : SpacetimePt4) 1 => Metric.ball V.1 (r_V V))
            (fun _ => Metric.isOpen_ball)
            (fun V hV => mem_iUnion.mpr ⟨⟨V, hV⟩, Metric.mem_ball_self (hrV_pos ⟨V, hV⟩)⟩)
        have hFsph_ne : F_sph.Nonempty := by
          have hv0 : basisE4 0 ∈ Metric.sphere (0 : SpacetimePt4) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_basisE4_zero]
          obtain ⟨V₀, hV₀⟩ := mem_iUnion₂.mp (hF_cov hv0)
          exact ⟨V₀, hV₀.1⟩
        let δ_lat : ℝ := F_sph.inf' hFsph_ne r_V
        have hδlat_pos : 0 < δ_lat := (Finset.lt_inf'_iff _).mpr fun V _ => hrV_pos V
        have hball_sub_U₀ : Metric.ball q_star δ_lat ⊆ U₀ := by
          obtain ⟨V₀, hV₀⟩ := hFsph_ne
          exact (Metric.ball_subset_ball (Finset.inf'_le _ hV₀)).trans (hrV_sub V₀)
        have hlat_cone_pos : ∀ q ∈ Metric.ball q_star δ_lat, ∀ w : Fin 4 → ℝ,
            dotProduct w ((g4 q).mulVec w) ≤ 0 → 0 < w 0 →
            0 < w 0 + ∑ i : Fin 3, (spatialPart4 q i / ‖spatialPart4 q‖) * w (spatialIdx4 i) := by
          intro q hq w hw_cas hw0_pos
          let W_pt : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm w
          have hWn_pos : 0 < ‖W_pt‖ := by
            have h0 : |W_pt 0| ≤ ‖W_pt‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le W_pt 0
            have hW0 : W_pt 0 = w 0 := rfl
            rw [hW0] at h0
            linarith [abs_of_pos hw0_pos, h0]
          let V_unit : SpacetimePt4 := ‖W_pt‖⁻¹ • W_pt
          have hV_sph : V_unit ∈ Metric.sphere (0 : SpacetimePt4) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hWn_pos.ne']
          obtain ⟨V_c, hVc_F, hV_in⟩ := mem_iUnion₂.mp (hF_cov hV_sph)
          have hq_Vc : q ∈ Metric.ball q_star (r_V V_c) :=
            Metric.ball_subset_ball (Finset.inf'_le _ hVc_F) hq
          have hG_gt := hrV_posG V_c q hq_Vc V_unit hV_in
          have h1_le : dotProduct (fun μ => V_unit μ) ((g4 q).mulVec (fun μ => V_unit μ)) ≤ 0 := by
            have hfn : (fun μ => V_unit μ) = ‖W_pt‖⁻¹ • w := rfl
            rw [hfn, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hWn_pos.le)
              (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hWn_pos.le) hw_cas)
          have h2_le : - V_unit 0 ≤ 0 := by
            change - (‖W_pt‖⁻¹ * w 0) ≤ 0
            nlinarith [inv_pos.mpr hWn_pos, hw0_pos]
          dsimp only [G_test] at hG_gt
          rcases lt_max_iff.mp hG_gt with hbad1 | hrest
          · linarith
          · rcases lt_max_iff.mp hrest with hbad2 | hgood
            · linarith
            · have hm := mul_lt_mul_of_pos_left hgood hWn_pos
              have hscale : ‖W_pt‖ *
                  (V_unit 0 + ∑ i : Fin 3,
                    (spatialPart4 q i / ‖spatialPart4 q‖) * V_unit (spatialIdx4 i)) =
                  w 0 + ∑ i : Fin 3,
                    (spatialPart4 q i / ‖spatialPart4 q‖) * w (spatialIdx4 i) := by
                change ‖W_pt‖ * (‖W_pt‖⁻¹ * w 0 +
                  ∑ i : Fin 3, (spatialPart4 q i / ‖spatialPart4 q‖) * (‖W_pt‖⁻¹ * w (spatialIdx4 i))) = _
                simp only [Fin.sum_univ_three]
                field_simp [hWn_pos.ne']
              rwa [mul_zero, hscale] at hm
        -- Choose `s₂ ∈ Ioc s_star b` so `γ '' Icc s_star s₂ ⊆ W.chart.source` and `c '' Icc s_star s₂ ⊆ ball q_star δ_lat`:
        let W_src : Set M := W.chart.source ∩ W.chart ⁻¹' Metric.ball q_star δ_lat
        have hWsrc_open : IsOpen W_src :=
          W.chart.continuousOn.isOpen_inter_preimage W.chart.open_source Metric.isOpen_ball
        have hγs_W : γ s_star ∈ W_src :=
          ⟨hγs_src, by rw [mem_preimage]; change c s_star ∈ _; rw [hcs_eq]; exact Metric.mem_ball_self hδlat_pos⟩
        have hnhds₂ : Icc a b ∩ γ ⁻¹' W_src ∈ nhdsWithin s_star (Icc a b) :=
          inter_mem self_mem_nhdsWithin
            ((hγ.continuousOn s_star ⟨hs_ge_a, hs_lt_b.le⟩).eventually (hWsrc_open.mem_nhds hγs_W))
        rw [Metric.mem_nhdsWithin_iff] at hnhds₂
        obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hnhds₂
        let s₂ : ℝ := min b (s_star + δ₂ / 2)
        have hs_lt₂ : s_star < s₂ := lt_min hs_lt_b (by linarith)
        have hs₂_le_b : s₂ ≤ b := min_le_left _ _
        have hmaps₂ : ∀ τ ∈ Icc s_star s₂, γ τ ∈ W.chart.source ∧ c τ ∈ Metric.ball q_star δ_lat := by
          intro τ hτ
          have hm : γ τ ∈ W_src := by
            refine (hδ₂_sub ⟨?_, le_trans hs_ge_a hτ.1, le_trans hτ.2 hs₂_le_b⟩).2
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have h1 : s₂ ≤ s_star + δ₂ / 2 := min_le_right _ _
            exact ⟨by linarith [hτ.1, hδ₂_pos], by linarith [hτ.2, h1, hδ₂_pos]⟩
          exact hm
        obtain ⟨⟨K₂, hlip₂⟩, hcas₂⟩ :=
          compatible_chart_props_of_isFutureCausalSegment dev W.compatible_chart hγ
            hs_ge_a hs_lt₂.le hs₂_le_b (fun τ hτ => (hmaps₂ τ hτ).1)
        -- Lipschitzness and a.e. nonnegativity of `f_lat ∘ c` on `[s_star, s₂]`:
        let f_lat : SpacetimePt4 → ℝ := fun q => q 0 + ‖spatialPart4 q‖
        have hflat_lip : LipschitzWith 2 f_lat := by
          refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
          rw [Real.dist_eq]
          dsimp only [f_lat]
          have h0_le : |x 0 - y 0| ≤ ‖x - y‖ := by
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
          have hsp_le : |‖spatialPart4 x‖ - ‖spatialPart4 y‖| ≤ ‖x - y‖ := by
            refine le_trans (abs_norm_sub_norm_le _ _) ?_
            have hsp_sub : spatialPart4 x - spatialPart4 y = spatialPart4 (x - y) := by
              rw [← spatialPartCLM4_apply, ← spatialPartCLM4_apply, ← map_sub, spatialPartCLM4_apply]
            rw [hsp_sub]
            have hsq : ‖spatialPart4 (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_four]
              have h0_nn : 0 ≤ ‖(x - y) 0‖ ^ 2 := sq_nonneg _
              have hs0 : spatialPart4 (x - y) 0 = (x - y) 1 := rfl
              have hs1 : spatialPart4 (x - y) 1 = (x - y) 2 := rfl
              have hs2 : spatialPart4 (x - y) 2 = (x - y) 3 := rfl
              rw [hs0, hs1, hs2]
              linarith
            nlinarith [norm_nonneg (spatialPart4 (x - y)), norm_nonneg (x - y), hsq]
          calc |(x 0 + ‖spatialPart4 x‖) - (y 0 + ‖spatialPart4 y‖)|
              = |(x 0 - y 0) + (‖spatialPart4 x‖ - ‖spatialPart4 y‖)| := by ring_nf
            _ ≤ |x 0 - y 0| + |‖spatialPart4 x‖ - ‖spatialPart4 y‖| := abs_add_le _ _
            _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h0_le hsp_le
            _ = ↑(2 : ℝ≥0) * dist x y := by rw [dist_eq_norm]; push_cast; ring
        have hfc_lip : LipschitzOnWith (2 * K₂) (f_lat ∘ c) (Icc s_star s₂) :=
          hflat_lip.comp_lipschitzOnWith hlip₂
        have huIcc₂ : uIcc s_star s₂ = Icc s_star s₂ := uIcc_of_le hs_lt₂.le
        have hac_fc : AbsolutelyContinuousOnInterval (f_lat ∘ c) s_star s₂ :=
          LipschitzOnWith.absolutelyContinuousOnInterval (huIcc₂ ▸ hfc_lip)
        obtain ⟨hdiff_c, _⟩ := lipschitzOnWith_spacetimePt4_ftc hs_lt₂.le hlip₂
        have hfc_deriv_nn : ∀ᵐ τ : ℝ ∂volume, τ ∈ Ioo s_star s₂ →
            0 ≤ deriv (f_lat ∘ c) τ := by
          filter_upwards [hcas₂, hdiff_c] with τ hcas_τ hdiff_τ hτ_ioo
          obtain ⟨hq_cas, htp_cas⟩ := hcas_τ hτ_ioo
          obtain ⟨_, hcoord_diff⟩ := hdiff_τ hτ_ioo
          have hcτ_full : c τ ∈ fullOpenCone4 R := by
            have hm := hstay_gt τ ⟨hτ_ioo.1, le_trans hτ_ioo.2.le hs₂_le_b⟩
            rw [himg_eq] at hm; exact hm.2
          have hcτ_cone : c τ ∈ shrinkingCone4 R := hfull_sub hcτ_full
          have hcτ_tgt : c τ ∈ W.chart.target := W.cone_subset_target hcτ_cone
          have hΦ_ev : W.chart.symm =ᶠ[nhds (c τ)] Φ := by
            filter_upwards [W.chart.open_target.mem_nhds hcτ_tgt] with y hy
            exact (W.eq_symm_on_target y hy).symm
          obtain ⟨hpm_eq, hpt_eq⟩ := pullbackMetric_and_timePairing_congr_nhds dev hΦ_ev
          rw [show W.chart (γ τ) = c τ from rfl, hpm_eq] at hq_cas
          rw [show W.chart (γ τ) = c τ from rfl, hpt_eq] at htp_cas
          have hv0_pos := (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
            W.chart.open_target Subset.rfl W.eq_symm_on_target hcτ_tgt
            (W.spatial_posDef (c τ) hcτ_cone) (W.t_future_increasing (c τ) hcτ_cone) hq_cas).mp htp_cas
          have hcτ_ball : c τ ∈ Metric.ball q_star δ_lat := (hmaps₂ τ (Ioo_subset_Icc_self hτ_ioo)).2
          have hcτ_sp_ne : spatialPart4 (c τ) ≠ 0 := (hball_sub_U₀ hcτ_ball).2
          have hd_lat := hasDerivAt_lateral_func4 (fun μ => (hcoord_diff μ).1.hasDerivAt) hcτ_sp_ne
          change 0 ≤ deriv (fun r => (c r) 0 + ‖spatialPart4 (c r)‖) τ
          rw [hd_lat.deriv]
          exact (hlat_cone_pos (c τ) hcτ_ball _ hq_cas hv0_pos).le
        have hint_nn : 0 ≤ ∫ τ in s_star..s₂, deriv (f_lat ∘ c) τ := by
          rw [intervalIntegral.integral_of_le hs_lt₂.le]
          refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
          have hne₂ : ∀ᵐ τ : ℝ ∂volume, τ ≠ s₂ := by simp [ae_iff, measure_singleton]
          filter_upwards [hfc_deriv_nn, hne₂] with τ hnn hne hτ_ioc
          exact hnn ⟨hτ_ioc.1, lt_of_le_of_ne hτ_ioc.2 hne⟩
        have hftc_fc := hac_fc.integral_deriv_eq_sub
        have hfc_start : (f_lat ∘ c) s_star = 0 := by
          dsimp only [Function.comp_apply, f_lat]
          rw [hcs_eq, hlat_eq]; ring
        have hfc_end_neg : (f_lat ∘ c) s₂ < 0 := by
          have hm := hstay_gt s₂ ⟨hs_lt₂, hs₂_le_b⟩
          rw [himg_eq] at hm
          have hcs₂_full : c s₂ ∈ fullOpenCone4 R := hm.2
          dsimp only [Function.comp_apply, f_lat]
          linarith [hcs₂_full.2.2]
        linarith [hint_nn, hftc_fc, hfc_start, hfc_end_neg]
      · exact heq_R.symm
    have hq_base : q_star ∈ coneBaseMargin4 R W.δ_base := by
      refine ⟨hq_base0, ?_⟩
      have h1 : ‖spatialPart4 q_star‖ ≤ R := by linarith [hq_K.2.2, hq_base0]
      linarith [h1, W.δ_base_pos]
    exact ⟨s_star, ⟨hs_ge_a, hs_lt_b⟩, hstay_gt, q_star, hq_base, hq_base0, hγ_eq_Φ⟩

/-- **Global Causal Convexity of `Φ '' fullOpenCone4 R` in `(M, dev)`**:
On any `StrictlyOutflowingWindow4 dev R Λ Φ` (`0 < R`), every future-directed causal segment
`γ : [a, b] → M` whose start `γ a` and end `γ b` both lie in `Φ '' fullOpenCone4 R` stays inside
`Φ '' fullOpenCone4 R` for all `s ∈ Icc a b`. -/
theorem fullOpenCone_causally_convex_in_M {M : Type*} [TopologicalSpace M] [T2Space M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    {a b : ℝ} {γ : ℝ → M}
    (hγ : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ)
    (hγa : γ a ∈ Φ '' fullOpenCone4 R)
    (hγb : γ b ∈ Φ '' fullOpenCone4 R) :
    ∀ s ∈ Icc a b, γ s ∈ Φ '' fullOpenCone4 R := by
  rcases cone_past_trapping_in_M dev hR W hγ hγb with hall | ⟨s_star, hs_mem, _, q_star, hq_base, hq_0, hγs_eq⟩
  · exact hall
  · exfalso
    obtain ⟨q_a, hqa_full, hΦqa⟩ := hγa
    obtain ⟨hfull_sub, _, _⟩ :=
      window_image_fullOpenCone4_eq_and_isOpen le_rfl W.toShrinkingVacuumEndWindow4
    have hqa_cone : q_a ∈ shrinkingCone4 R := hfull_sub hqa_full
    -- First show `a < s_star` (since `q_a 0 > -R = q_star 0` and `Φ = W.chart.symm` is injective on `W.chart.target`):
    have ha_lt_s : a < s_star := by
      refine lt_of_le_of_ne hs_mem.1 ?_
      intro heq
      subst heq
      have hqa_tgt : q_a ∈ W.chart.target := W.cone_subset_target hqa_cone
      have hq_tgt : q_star ∈ W.chart.target := W.base_subset_target hq_base
      have hsymm_eq : W.chart.symm q_a = W.chart.symm q_star := by
        rw [← W.eq_symm_on_target q_a hqa_tgt, ← W.eq_symm_on_target q_star hq_tgt, hΦqa, hγs_eq]
      have hqq : q_a = q_star := by
        rw [← W.chart.right_inv hqa_tgt, hsymm_eq, W.chart.right_inv hq_tgt]
      have h0_eq := congrArg (fun q : SpacetimePt4 => q 0) hqq
      linarith [hqa_full.1, h0_eq, hq_0]
    -- Shoot backwards from `q_a` (`-R < q_a 0`) to `b₁ ∈ coneBaseMargin4 R W.δ_base`:
    obtain ⟨b₁, hb₁_base, _, _, hcurve₁⟩ :=
      (forall_shrinkingCone_inCausalFuture_and_reaches_from_base dev hR W).1 q_a hqa_cone hqa_full.1
    have hcurve₂ : HasFutureCausalCurve4 dev (Φ q_a) (Φ q_star) :=
      ⟨a, s_star, γ, ha_lt_s, hγ.restrict le_rfl ha_lt_s.le hs_mem.2.le, hΦqa.symm, hγs_eq⟩
    exact W.base_acausal (Φ b₁) (mem_image_of_mem Φ hb₁_base)
      (Φ q_star) (mem_image_of_mem Φ hq_base) (hcurve₁.trans hcurve₂)

/-! ## Section 2. Synchronous Causal Curves, Arzelà–Ascoli Limits, and `ThickenedSyncPatchData4` -/

/-- Locally Lipschitz future-directed causal curve segment `σ : [a, b] → Ω` in a synchronous
coordinate domain `(Ω, g)`. -/
structure IsSyncFutureCausalSeg4 (g : Sym2Field4) (Ω : Set SpacetimePt4)
    (a b : ℝ) (σ : ℝ → SpacetimePt4) : Prop where
  le_ab : a ≤ b
  maps_to : ∀ s ∈ Icc a b, σ s ∈ Ω
  lipschitz : ∃ K : ℝ≥0, LipschitzOnWith K σ (Icc a b)
  ae_causal :
    ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b →
      let v : Fin 4 → ℝ := fun μ => deriv (fun r => σ r μ) s
      dotProduct v ((g (σ s)).mulVec v) ≤ 0 ∧ 0 < v 0

/-- Coordinate-time (`u`-parameterized) `2`-Lipschitz causal curve `u ↦ mkSpacetimePt4 u (γ u)` on
`[u₁, u₂]` in a synchronous near-Minkowski domain `(Ω, g)`. -/
structure IsSyncTimeCausalCurve4 (g : Sym2Field4) (Ω : Set SpacetimePt4)
    (u₁ u₂ : ℝ) (γ : ℝ → Vec3) : Prop where
  le_u : u₁ ≤ u₂
  maps_to : ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ Ω
  lipschitz : LipschitzOnWith 2 γ (Icc u₁ u₂)
  ae_spatial_speed :
    ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁ u₂ →
      let w : Fin 3 → ℝ := fun i => deriv (fun r => γ r i) u
      dotProduct w ((admSpatialBlock4 g (mkSpacetimePt4 u (γ u))).mulVec w) ≤ 1

/-- Quadratic decomposition and spatial norm bounds for any synchronous matrix `G` within `1 / 100`
of `etaMat4` in `L¹` matrix norm. -/
lemma sync_near_mink_spatial_bounds {g : Sym2Field4} {z : SpacetimePt4}
    (hsync : g z 0 0 = -1 ∧
      ∀ i : Fin 3, g z 0 (spatialIdx4 i) = 0 ∧ g z (spatialIdx4 i) 0 = 0)
    (hnear : matL1Norm4 (g z - etaMat4) ≤ 1 / 100) :
    (∀ v : Fin 4 → ℝ,
      dotProduct v ((g z).mulVec v) =
        -(v 0) ^ 2 +
          dotProduct (fun i => v (spatialIdx4 i))
            ((admSpatialBlock4 g z).mulVec (fun i => v (spatialIdx4 i)))) ∧
    (∀ w : Vec3,
      (99 / 100 : ℝ) * ‖w‖ ^ 2 ≤
        dotProduct (fun i => w i) ((admSpatialBlock4 g z).mulVec (fun i => w i)) ∧
      dotProduct (fun i => w i) ((admSpatialBlock4 g z).mulVec (fun i => w i)) ≤
        (101 / 100 : ℝ) * ‖w‖ ^ 2) ∧
    (∀ v : Fin 4 → ℝ,
      dotProduct v ((g z).mulVec v) ≤ 0 → 0 ≤ v 0 →
        ∑ i : Fin 3, (v (spatialIdx4 i)) ^ 2 ≤ (100 / 99 : ℝ) * (v 0) ^ 2) := by
  have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
  have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
  have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
  have hquad : ∀ v : Fin 4 → ℝ,
      dotProduct v ((g z).mulVec v) =
        -(v 0) ^ 2 +
          dotProduct (fun i => v (spatialIdx4 i))
            ((admSpatialBlock4 g z).mulVec (fun i => v (spatialIdx4 i))) := by
    intro v
    dsimp only [dotProduct, Matrix.mulVec, admSpatialBlock4, Matrix.of_apply]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, hs0, hs1, hs2]
    rw [hsync.1, (hsync.2 0).1, (hsync.2 0).2, (hsync.2 1).1, (hsync.2 1).2,
      (hsync.2 2).1, (hsync.2 2).2]
    ring
  have hsp_l1 : (∑ i : Fin 3, ∑ j : Fin 3,
      |admSpatialBlock4 g z i j - (if i = j then (1 : ℝ) else 0)|) ≤ 1 / 100 := by
    have hle : (∑ i : Fin 3, ∑ j : Fin 3,
        |admSpatialBlock4 g z i j - (if i = j then (1 : ℝ) else 0)|) ≤
        matL1Norm4 (g z - etaMat4) := by
      dsimp only [matL1Norm4, admSpatialBlock4, etaMat4, minkowskiMetric4]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.of_apply, Matrix.sub_apply,
        Matrix.diagonal_apply]
      norm_num [spatialIdx4]
      have h00 : 0 ≤ |g z 0 0 + 1| := abs_nonneg _
      have h01 : 0 ≤ |g z 0 1| := abs_nonneg _
      have h02 : 0 ≤ |g z 0 2| := abs_nonneg _
      have h03 : 0 ≤ |g z 0 3| := abs_nonneg _
      have h10 : 0 ≤ |g z 1 0| := abs_nonneg _
      have h20 : 0 ≤ |g z 2 0| := abs_nonneg _
      have h30 : 0 ≤ |g z 3 0| := abs_nonneg _
      linarith
    exact le_trans hle hnear
  have hwbds : ∀ w : Vec3,
      (99 / 100 : ℝ) * ‖w‖ ^ 2 ≤
        dotProduct (fun i => w i) ((admSpatialBlock4 g z).mulVec (fun i => w i)) ∧
      dotProduct (fun i => w i) ((admSpatialBlock4 g z).mulVec (fun i => w i)) ≤
        (101 / 100 : ℝ) * ‖w‖ ^ 2 := by
    intro w
    have hSw : ‖w‖ ^ 2 = ∑ i : Fin 3, (w i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    let S_w : ℝ := ∑ i : Fin 3, (w i) ^ 2
    have hSw_nn : 0 ≤ S_w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdiff_q :
        dotProduct (fun i => w i) ((admSpatialBlock4 g z).mulVec (fun i => w i)) - S_w =
          ∑ i : Fin 3, ∑ j : Fin 3,
            (w i * w j) * (admSpatialBlock4 g z i j - (if i = j then 1 else 0)) := by
      dsimp only [dotProduct, Matrix.mulVec, S_w]
      simp only [Fin.sum_univ_three]
      norm_num
      ring
    have hij_le : ∀ i j : Fin 3, |w i * w j| ≤ S_w := by
      intro i j
      have hi : (w i) ^ 2 ≤ S_w :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hj : (w j) ^ 2 ≤ S_w :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (w i + w j)], by nlinarith [sq_nonneg (w i - w j)]⟩
    have herr : |dotProduct (fun i => w i) ((admSpatialBlock4 g z).mulVec (fun i => w i)) - S_w| ≤
        (1 / 100 : ℝ) * S_w := by
      rw [hdiff_q]
      calc |∑ i : Fin 3, ∑ j : Fin 3,
              (w i * w j) * (admSpatialBlock4 g z i j - (if i = j then 1 else 0))|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3,
              |w i * w j| * |admSpatialBlock4 g z i j - (if i = j then 1 else 0)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun i _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun j _ => by rw [abs_mul])
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
              S_w * |admSpatialBlock4 g z i j - (if i = j then 1 else 0)| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hij_le i j) (abs_nonneg _)
        _ = S_w * ∑ i : Fin 3, ∑ j : Fin 3,
              |admSpatialBlock4 g z i j - (if i = j then 1 else 0)| := by
            simp only [← Finset.mul_sum]
        _ ≤ S_w * (1 / 100 : ℝ) := mul_le_mul_of_nonneg_left hsp_l1 hSw_nn
        _ = (1 / 100 : ℝ) * S_w := mul_comm _ _
    obtain ⟨h1, h2⟩ := abs_le.mp herr
    rw [hSw]
    exact ⟨by dsimp only [S_w] at h1; linarith, by dsimp only [S_w] at h2; linarith⟩
  refine ⟨hquad, hwbds, fun v hcas _ => ?_⟩
  let w : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => v (spatialIdx4 i)
  have hw_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, (v (spatialIdx4 i)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  have h1 := (hwbds w).1
  have h2 : dotProduct (fun i => w i) ((admSpatialBlock4 g z).mulVec (fun i => w i)) ≤ (v 0) ^ 2 := by
    have hq := hquad v
    have hfeq : (fun i : Fin 3 => w i) = fun i => v (spatialIdx4 i) := rfl
    rw [hfeq]
    linarith [hcas, hq]
  rw [hw_sq] at h1
  nlinarith [h1, h2]


/-- Coordinate Lipschitzness and FTC for `LipschitzOnWith K γ (Icc a b)` (`γ : ℝ → Vec3`). -/
lemma lipschitzOnWith_vec3_ftc {K : ℝ≥0} {γ : ℝ → Vec3} {a b : ℝ}
    (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    (∀ᵐ u : ℝ ∂volume, u ∈ Ioo a b → DifferentiableAt ℝ γ u ∧
      ∀ i : Fin 3, DifferentiableAt ℝ (fun r => γ r i) u ∧
        |deriv (fun r => γ r i) u| ≤ (K : ℝ)) ∧
    ∀ i : Fin 3,
      IntervalIntegrable (deriv fun r => γ r i) volume a b ∧
      (∫ u in a..b, deriv (fun r => γ r i) u) = γ b i - γ a i := by
  have hcoord : ∀ i : Fin 3, LipschitzOnWith K (fun r => γ r i) (Icc a b) := fun i => by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_
    have h1 : |γ r₁ i - γ r₂ i| ≤ ‖γ r₁ - γ r₂‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (γ r₁ - γ r₂) i
    rw [Real.dist_eq]
    rw [← dist_eq_norm] at h1
    exact le_trans h1 (hγ.dist_le_mul r₁ hr₁ r₂ hr₂)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hac : ∀ i : Fin 3, AbsolutelyContinuousOnInterval (fun r => γ r i) a b :=
    fun i => LipschitzOnWith.absolutelyContinuousOnInterval (huIcc ▸ hcoord i)
  have hae_i : ∀ i : Fin 3, ∀ᵐ u : ℝ ∂volume,
      u ∈ Ioo a b → DifferentiableAt ℝ (fun r => γ r i) u := by
    intro i
    filter_upwards [(hac i).ae_differentiableAt] with u hu hu_mem
    exact hu (huIcc ▸ Ioo_subset_Icc_self hu_mem)
  refine ⟨?_, fun i => ⟨(hac i).intervalIntegrable_deriv, (hac i).integral_deriv_eq_sub⟩⟩
  filter_upwards [ae_all_iff.mpr hae_i] with u hu hu_mem
  have hdiff_i : ∀ i : Fin 3, DifferentiableAt ℝ (fun r => γ r i) u := fun i => hu i hu_mem
  have hdiff_γ : DifferentiableAt ℝ γ u := by
    have hsum : γ = fun r => ∑ i : Fin 3, (γ r i) • basisVec3 i := by
      funext r; apply PiLp.ext; intro i
      rw [piLp_sum_apply, Finset.sum_eq_single i]
      · have hb : basisVec3 i i = 1 := by simp [basisVec3, EuclideanSpace.single]
        simp only [PiLp.smul_apply, smul_eq_mul, hb, mul_one]
      · intro j _ hne
        have hb : basisVec3 j i = 0 := by simp [basisVec3, EuclideanSpace.single, Ne.symm hne]
        simp only [PiLp.smul_apply, smul_eq_mul, hb, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsum]
    exact DifferentiableAt.fun_sum fun i _ => (hdiff_i i).smul_const (basisVec3 i)
  refine ⟨hdiff_γ, fun i => ⟨hdiff_i i, ?_⟩⟩
  have hnhds : Icc a b ∈ nhds u := Icc_mem_nhds hu_mem.1 hu_mem.2
  have hsl := (hdiff_i i).hasDerivAt.tendsto_slope_zero.norm
  rw [Real.norm_eq_abs] at hsl
  refine le_of_tendsto hsl ?_
  rw [eventually_nhdsWithin_iff]
  have hev : ∀ᶠ t : ℝ in nhds 0, u + t ∈ Icc a b :=
    (continuous_const.add continuous_id : Continuous fun t : ℝ => u + t).continuousAt.tendsto
      (show Icc a b ∈ nhds (u + 0) by simpa only [add_zero] using hnhds)
  filter_upwards [hev] with t ht _ht0
  have hd := (hcoord i).dist_le_mul u (Ioo_subset_Icc_self hu_mem) (u + t) ht
  rw [Real.dist_eq, Real.dist_eq, show u - (u + t) = -t by ring, abs_neg] at hd
  change ‖t⁻¹ • (γ (u + t) i - γ u i)‖ ≤ (K : ℝ)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
    show γ (u + t) i - γ u i = -(γ u i - γ (u + t) i) by ring, abs_neg]
  by_cases ht_zero : |t| = 0
  · simp [ht_zero]
  · rw [inv_mul_le_iff₀ (lt_of_le_of_ne (abs_nonneg t) (Ne.symm ht_zero))]
    linarith [hd]

/-- Every `IsSyncTimeCausalCurve4 g Ω u₁ u₂ γ` induces an `IsSyncFutureCausalSeg4 g Ω u₁ u₂`
when `g` is synchronous on `Ω`. -/
lemma isSyncFutureCausalSeg4_of_timeCausal {g : Sym2Field4} {Ω : Set SpacetimePt4}
    (hsync : ∀ z ∈ Ω, g z 0 0 = -1 ∧
      ∀ i : Fin 3, g z 0 (spatialIdx4 i) = 0 ∧ g z (spatialIdx4 i) 0 = 0)
    {u₁ u₂ : ℝ} {γ : ℝ → Vec3} (hγ : IsSyncTimeCausalCurve4 g Ω u₁ u₂ γ) :
    IsSyncFutureCausalSeg4 g Ω u₁ u₂ (fun u => mkSpacetimePt4 u (γ u)) := by
  let σ : ℝ → SpacetimePt4 := fun u => mkSpacetimePt4 u (γ u)
  have hlip_σ : LipschitzOnWith 3 σ (Icc u₁ u₂) := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_
    rw [dist_eq_norm]
    have hsp_le : ‖γ r₁ - γ r₂‖ ≤ 2 * dist r₁ r₂ := by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using hγ.lipschitz.dist_le_mul r₁ hr₁ r₂ hr₂
    have hsq : ‖σ r₁ - σ r₂‖ ^ 2 ≤ (3 * dist r₁ r₂) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h0 : ‖(σ r₁ - σ r₂) 0‖ ^ 2 = (dist r₁ r₂) ^ 2 := by
        dsimp only [σ]
        rw [PiLp.sub_apply, mkSpacetimePt4_zero, mkSpacetimePt4_zero, Real.norm_eq_abs, sq_abs,
          Real.dist_eq, sq_abs]
      have hsp_sq : ‖(σ r₁ - σ r₂) 1‖ ^ 2 + ‖(σ r₁ - σ r₂) 2‖ ^ 2 + ‖(σ r₁ - σ r₂) 3‖ ^ 2 =
          ‖γ r₁ - γ r₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        dsimp only [σ]
        have s0 : (mkSpacetimePt4 r₁ (γ r₁) - mkSpacetimePt4 r₂ (γ r₂)) 1 = (γ r₁ - γ r₂) 0 := rfl
        have s1 : (mkSpacetimePt4 r₁ (γ r₁) - mkSpacetimePt4 r₂ (γ r₂)) 2 = (γ r₁ - γ r₂) 1 := rfl
        have s2 : (mkSpacetimePt4 r₁ (γ r₁) - mkSpacetimePt4 r₂ (γ r₂)) 3 = (γ r₁ - γ r₂) 2 := rfl
        rw [s0, s1, s2]
      have hsp_sq_le : ‖γ r₁ - γ r₂‖ ^ 2 ≤ (2 * dist r₁ r₂) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsp_le 2
      nlinarith [h0, hsp_sq, hsp_sq_le, dist_nonneg (x := r₁) (y := r₂)]
    have h3nn : 0 ≤ (3 : ℝ) * dist r₁ r₂ := by positivity
    have hle : ‖σ r₁ - σ r₂‖ ≤ 3 * dist r₁ r₂ := by nlinarith [norm_nonneg (σ r₁ - σ r₂), h3nn, hsq]
    simpa only [NNReal.coe_ofNat] using hle
  refine {
    le_ab := hγ.le_u
    maps_to := hγ.maps_to
    lipschitz := ⟨3, hlip_σ⟩
    ae_causal := ?_
  }
  filter_upwards [hγ.ae_spatial_speed] with u hsp hu_ioo
  have hzu : σ u ∈ Ω := hγ.maps_to u (Ioo_subset_Icc_self hu_ioo)
  have hd0 : deriv (fun r => σ r 0) u = 1 := by
    have hfn : (fun r => σ r 0) = fun r => r := rfl
    rw [hfn, deriv_id'']
  have hdi : ∀ i : Fin 3, deriv (fun r => σ r (spatialIdx4 i)) u = deriv (fun r => γ r i) u :=
    fun _ => rfl
  have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
  have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
  have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
  let v : Fin 4 → ℝ := fun μ => deriv (fun r => σ r μ) u
  have hquad : dotProduct v ((g (σ u)).mulVec v) =
      -(v 0) ^ 2 +
        dotProduct (fun i => deriv (fun r => γ r i) u)
          ((admSpatialBlock4 g (σ u)).mulVec (fun i => deriv (fun r => γ r i) u)) := by
    dsimp only [dotProduct, Matrix.mulVec, admSpatialBlock4, Matrix.of_apply, v]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, hs0, hs1, hs2, hdi]
    obtain ⟨hg00, hg0i⟩ := hsync (σ u) hzu
    rw [hg00, (hg0i 0).1, (hg0i 0).2, (hg0i 1).1, (hg0i 1).2, (hg0i 2).1, (hg0i 2).2]
    ring
  dsimp only
  change dotProduct v ((g (σ u)).mulVec v) ≤ 0 ∧ 0 < v 0
  have hv0 : v 0 = 1 := hd0
  rw [hquad, hv0]
  exact ⟨by linarith [hsp hu_ioo], zero_lt_one⟩

set_option maxHeartbeats 800000 in
/-- Reparameterizes any `IsSyncFutureCausalSeg4 g Ω a b σ` (where `g` is synchronous, symmetric,
continuous on `Ω`, and within `1 / 100` of `etaMat4` on `Ω`) into a coordinate-time `2`-Lipschitz
`IsSyncTimeCausalCurve4 g Ω (σ a 0) (σ b 0) γ` with `γ (σ a 0) = spatialPart4 (σ a)`,
`γ (σ b 0) = spatialPart4 (σ b)`, and `∀ u ∈ Icc (σ a 0) (σ b 0), mkSpacetimePt4 u (γ u) ∈ σ '' Icc a b`. -/
theorem exists_syncTimeCausalCurve4_of_futureCausalSeg {g : Sym2Field4} {Ω : Set SpacetimePt4}
    (hsync : ∀ z ∈ Ω, g z 0 0 = -1 ∧
      ∀ i : Fin 3, g z 0 (spatialIdx4 i) = 0 ∧ g z (spatialIdx4 i) 0 = 0)
    (hsym : ∀ z ∈ Ω, (g z).IsSymm)
    (hnear : ∀ z ∈ Ω, matL1Norm4 (g z - etaMat4) ≤ 1 / 100)
    (hg_cont : ∀ i j : Fin 3, ContinuousOn (fun z => admSpatialBlock4 g z i j) Ω)
    {a b : ℝ} {σ : ℝ → SpacetimePt4}
    (hσ : IsSyncFutureCausalSeg4 g Ω a b σ) :
    ∃ γ : ℝ → Vec3,
      IsSyncTimeCausalCurve4 g Ω (σ a 0) (σ b 0) γ ∧
      γ (σ a 0) = spatialPart4 (σ a) ∧
      γ (σ b 0) = spatialPart4 (σ b) ∧
      (∀ s ∈ Icc a b, γ (σ s 0) = spatialPart4 (σ s)) ∧
      (∀ u ∈ Icc (σ a 0) (σ b 0), mkSpacetimePt4 u (γ u) ∈ σ '' Icc a b) := by
  obtain ⟨K, hlip⟩ := hσ.lipschitz
  obtain ⟨hdiff_ae, hftc⟩ := lipschitzOnWith_spacetimePt4_ftc hσ.le_ab hlip
  -- Increment bounds `0 ≤ σ s₂ 0 - σ s₁ 0` and `‖spatialPart4 (σ s₂) - spatialPart4 (σ s₁)‖ ≤ (3/2) * (σ s₂ 0 - σ s₁ 0)`:
  have hinc : ∀ s₁ s₂ : ℝ, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      0 ≤ σ s₂ 0 - σ s₁ 0 ∧
      ∀ ξ : Fin 3 → ℝ,
        |∑ i : Fin 3, ξ i * (spatialPart4 (σ s₂) i - spatialPart4 (σ s₁) i)| ≤
          ∫ s in s₁..s₂,
            Real.sqrt (∑ i : Fin 3, (ξ i) ^ 2) * ((100 / 99 : ℝ) * deriv (fun r => σ r 0) s) := by
    intro s₁ s₂ has₁ hs₁₂ hs₂b
    have hsub : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc has₁ hs₂b
    obtain ⟨_, hftc_sub⟩ := lipschitzOnWith_spacetimePt4_ftc hs₁₂ (hlip.mono hsub)
    have hpos_ae : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo s₁ s₂ →
        0 ≤ deriv (fun r => σ r 0) s ∧
        ∑ i : Fin 3, (deriv (fun r => σ r (spatialIdx4 i)) s) ^ 2 ≤
          (100 / 99 : ℝ) * (deriv (fun r => σ r 0) s) ^ 2 := by
      filter_upwards [hσ.ae_causal] with s hcas hs_ioo
      have hs_ab : s ∈ Ioo a b := ⟨lt_of_le_of_lt has₁ hs_ioo.1, lt_of_lt_of_le hs_ioo.2 hs₂b⟩
      obtain ⟨hq, hv0⟩ := hcas hs_ab
      have hz := hσ.maps_to s (Ioo_subset_Icc_self hs_ab)
      have hbds := (sync_near_mink_spatial_bounds (hsync (σ s) hz) (hnear (σ s) hz)).2.2
        (fun μ => deriv (fun r => σ r μ) s) hq hv0.le
      exact ⟨hv0.le, hbds⟩
    have hint0_nn : 0 ≤ ∫ s in s₁..s₂, deriv (fun r => σ r 0) s := by
      rw [intervalIntegral.integral_of_le hs₁₂]
      refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
      have hneb : ∀ᵐ s : ℝ ∂volume, s ≠ s₂ := by simp [ae_iff, measure_singleton]
      filter_upwards [hpos_ae, hneb] with s hp hne hs_ioc
      exact (hp ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hne⟩).1
    refine ⟨by linarith [hint0_nn, (hftc_sub 0).2], fun ξ => ?_⟩
    have hsum_eq : ∑ i : Fin 3, ξ i * (spatialPart4 (σ s₂) i - spatialPart4 (σ s₁) i) =
        ∫ s in s₁..s₂, ∑ i : Fin 3, ξ i * deriv (fun r => σ r (spatialIdx4 i)) s := by
      have hi_eq : ∀ i : Fin 3,
          ξ i * (spatialPart4 (σ s₂) i - spatialPart4 (σ s₁) i) =
            ∫ s in s₁..s₂, ξ i * deriv (fun r => σ r (spatialIdx4 i)) s := by
        intro i
        have h1 := (hftc_sub (spatialIdx4 i)).2
        have hsp_eq : ∀ z : SpacetimePt4, spatialPart4 z i = z (spatialIdx4 i) := fun _ => rfl
        rw [hsp_eq, hsp_eq, ← h1, ← intervalIntegral.integral_const_mul]
      simp_rw [hi_eq]
      exact (intervalIntegral.integral_finsetSum fun i _ =>
        (hftc_sub (spatialIdx4 i)).1.const_mul (ξ i)).symm
    rw [hsum_eq]
    have hint_rhs : IntervalIntegrable
        (fun s => Real.sqrt (∑ i : Fin 3, (ξ i) ^ 2) * ((100 / 99 : ℝ) * deriv (fun r => σ r 0) s))
        volume s₁ s₂ :=
      ((hftc_sub 0).1.const_mul (100 / 99 : ℝ)).const_mul _
    have hint_lhs : IntervalIntegrable
        (fun s => ∑ i : Fin 3, ξ i * deriv (fun r => σ r (spatialIdx4 i)) s) volume s₁ s₂ :=
      IntervalIntegrable.sum Finset.univ fun i _ => (hftc_sub (spatialIdx4 i)).1.const_mul (ξ i)
    rw [intervalIntegral.integral_of_le hs₁₂, intervalIntegral.integral_of_le hs₁₂]
    refine le_trans abs_integral_le_integral_abs ?_
    have hint_abs : IntegrableOn (fun s => |∑ i : Fin 3, ξ i * deriv (fun r => σ r (spatialIdx4 i)) s|)
        (Ioc s₁ s₂) volume :=
      hint_lhs.norm.1
    refine integral_mono_ae hint_abs hint_rhs.1 ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
    have hneb : ∀ᵐ s : ℝ ∂volume, s ≠ s₂ := by simp [ae_iff, measure_singleton]
    filter_upwards [hpos_ae, hneb] with s hp hne hs_ioc
    obtain ⟨hv0_nn, hsp_sq⟩ := hp ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hne⟩
    let d_i : Fin 3 → ℝ := fun i => deriv (fun r => σ r (spatialIdx4 i)) s
    have hcs : (∑ i : Fin 3, ξ i * d_i i) ^ 2 ≤
        (∑ i : Fin 3, (ξ i) ^ 2) * (∑ i : Fin 3, (d_i i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ξ d_i
    have h100 : (100 / 99 : ℝ) ≤ (100 / 99 : ℝ) ^ 2 := by norm_num
    have hprod_le : (∑ i : Fin 3, ξ i * d_i i) ^ 2 ≤
        (Real.sqrt (∑ i : Fin 3, (ξ i) ^ 2) * ((100 / 99 : ℝ) * deriv (fun r => σ r 0) s)) ^ 2 := by
      have hξ_nn : 0 ≤ ∑ i : Fin 3, (ξ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (∑ i : Fin 3, ξ i * d_i i) ^ 2
          ≤ (∑ i : Fin 3, (ξ i) ^ 2) * ((100 / 99 : ℝ) * (deriv (fun r => σ r 0) s) ^ 2) :=
            le_trans hcs (mul_le_mul_of_nonneg_left hsp_sq hξ_nn)
        _ ≤ (∑ i : Fin 3, (ξ i) ^ 2) * ((100 / 99 : ℝ) ^ 2 * (deriv (fun r => σ r 0) s) ^ 2) := by
            have h1 : (100 / 99 : ℝ) * (deriv (fun r => σ r 0) s) ^ 2 ≤
                (100 / 99 : ℝ) ^ 2 * (deriv (fun r => σ r 0) s) ^ 2 :=
              mul_le_mul_of_nonneg_right h100 (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left h1 hξ_nn
        _ = (Real.sqrt (∑ i : Fin 3, (ξ i) ^ 2) *
              ((100 / 99 : ℝ) * deriv (fun r => σ r 0) s)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hξ_nn, mul_pow]
    have hrhs_nn : 0 ≤ Real.sqrt (∑ i : Fin 3, (ξ i) ^ 2) *
        ((100 / 99 : ℝ) * deriv (fun r => σ r 0) s) := by positivity
    exact abs_le.mpr (abs_le_of_sq_le_sq' hprod_le hrhs_nn)
  -- Consequence: `‖spatialPart4 (σ s₂) - spatialPart4 (σ s₁)‖ ≤ 2 * (σ s₂ 0 - σ s₁ 0)` for `a ≤ s₁ ≤ s₂ ≤ b`:
  have hsp_lip_u : ∀ s₁ s₂ : ℝ, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      ‖spatialPart4 (σ s₂) - spatialPart4 (σ s₁)‖ ≤ 2 * (σ s₂ 0 - σ s₁ 0) := by
    intro s₁ s₂ has₁ hs₁₂ hs₂b
    let Δx : Vec3 := spatialPart4 (σ s₂) - spatialPart4 (σ s₁)
    by_cases hΔ0 : Δx = 0
    · have h0 := (hinc s₁ s₂ has₁ hs₁₂ hs₂b).1
      change ‖Δx‖ ≤ _; rw [hΔ0, norm_zero]; linarith
    · have hnorm_pos : 0 < ‖Δx‖ := norm_pos_iff.mpr hΔ0
      let ξ : Fin 3 → ℝ := fun i => Δx i / ‖Δx‖
      have hξ_sq : ∑ i : Fin 3, (ξ i) ^ 2 = 1 := by
        have h1 : ‖Δx‖ ^ 2 = ∑ i : Fin 3, (Δx i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        dsimp only [ξ]
        simp_rw [div_pow, ← Finset.sum_div, ← h1]
        exact div_self (pow_ne_zero 2 hnorm_pos.ne')
      have hbd := (hinc s₁ s₂ has₁ hs₁₂ hs₂b).2 ξ
      have hlhs : ∑ i : Fin 3, ξ i * (spatialPart4 (σ s₂) i - spatialPart4 (σ s₁) i) = ‖Δx‖ := by
        have h1 : ‖Δx‖ ^ 2 = ∑ i : Fin 3, (Δx i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        change ∑ i : Fin 3, (Δx i / ‖Δx‖) * Δx i = ‖Δx‖
        have h2 : (∑ i : Fin 3, (Δx i / ‖Δx‖) * Δx i) = (∑ i : Fin 3, (Δx i) ^ 2) / ‖Δx‖ := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h2, ← h1, sq, mul_div_cancel_right₀ _ hnorm_pos.ne']
      rw [hlhs, abs_of_pos hnorm_pos, hξ_sq, Real.sqrt_one] at hbd
      have hsub : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc has₁ hs₂b
      obtain ⟨_, hftc_sub⟩ := lipschitzOnWith_spacetimePt4_ftc hs₁₂ (hlip.mono hsub)
      have hrhs : (∫ s in s₁..s₂, (1 : ℝ) * ((100 / 99 : ℝ) * deriv (fun r => σ r 0) s)) =
          (100 / 99 : ℝ) * (σ s₂ 0 - σ s₁ 0) := by
        simp_rw [one_mul]
        rw [intervalIntegral.integral_const_mul, (hftc_sub 0).2]
      rw [hrhs] at hbd
      have h0 := (hinc s₁ s₂ has₁ hs₁₂ hs₂b).1
      change ‖Δx‖ ≤ 2 * (σ s₂ 0 - σ s₁ 0)
      linarith
  -- Right-inverse time selector `s_of(u) := sInf {s ∈ Icc a b | u ≤ σ s 0}`:
  let u₁ := σ a 0
  let u₂ := σ b 0
  have hu12 : u₁ ≤ u₂ := by
    have h0 := (hinc a b le_rfl hσ.le_ab le_rfl).1
    dsimp only [u₁, u₂]; linarith
  have hσ0_cont : ContinuousOn (fun s => σ s 0) (Icc a b) :=
    ((coordCLM4 0).continuous.comp_continuousOn hlip.continuousOn)
  have hσ0_mono : MonotoneOn (fun s => σ s 0) (Icc a b) := by
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    linarith [(hinc s₁ s₂ hs₁.1 hs₁₂ hs₂.2).1]
  let s_of : ℝ → ℝ := fun u =>
    if u < u₁ then a else if u₂ < u then b else sInf {s ∈ Icc a b | u ≤ σ s 0}
  have hs_of_props : ∀ u ∈ Icc u₁ u₂, s_of u ∈ Icc a b ∧ σ (s_of u) 0 = u := by
    intro u hu
    have hnot1 : ¬ u < u₁ := not_lt.mpr hu.1
    have hnot2 : ¬ u₂ < u := not_lt.mpr hu.2
    have hdef : s_of u = sInf {s ∈ Icc a b | u ≤ σ s 0} := by
      dsimp only [s_of]; simp [hnot1, hnot2]
    let S_u : Set ℝ := {s ∈ Icc a b | u ≤ σ s 0}
    have hb_Su : b ∈ S_u := ⟨⟨hσ.le_ab, le_rfl⟩, hu.2⟩
    have hSu_bdd : BddBelow S_u := ⟨a, fun _ h => h.1.1⟩
    have hSu_cl : IsClosed S_u :=
      hσ0_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hmem_Su : sInf S_u ∈ S_u := hSu_cl.csInf_mem ⟨b, hb_Su⟩ hSu_bdd
    rw [hdef]
    refine ⟨hmem_Su.1, le_antisymm ?_ hmem_Su.2⟩
    by_contra hnot_le
    have hu_lt : u < σ (sInf S_u) 0 := not_le.mp hnot_le
    have ha_lt_s : a < sInf S_u := by
      refine lt_of_le_of_ne hmem_Su.1.1 ?_
      intro heq; rw [← heq] at hu_lt; dsimp only [u₁] at hu; linarith [hu.1, hu_lt]
    have hnhds : Icc a b ∩ (fun s => σ s 0) ⁻¹' Ioi u ∈ nhdsWithin (sInf S_u) (Icc a b) :=
      inter_mem self_mem_nhdsWithin ((hσ0_cont _ hmem_Su.1).eventually (isOpen_Ioi.mem_nhds hu_lt))
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
    let s' := max a (sInf S_u - δ / 2)
    have hs'_lt : s' < sInf S_u := max_lt ha_lt_s (by linarith)
    have hs'_Su : s' ∈ S_u := by
      have hm : s' ∈ Icc a b ∩ (fun s => σ s 0) ⁻¹' Ioi u := by
        refine hδ_sub ⟨?_, le_max_left _ _, le_trans hs'_lt.le hmem_Su.1.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : sInf S_u - δ / 2 ≤ s' := le_max_right _ _
        exact ⟨by linarith [h1, hδ_pos], by linarith [hs'_lt, hδ_pos]⟩
      exact ⟨hm.1, le_of_lt hm.2⟩
    linarith [csInf_le hSu_bdd hs'_Su, hs'_lt]
  let γ : ℝ → Vec3 := fun u => spatialPart4 (σ (s_of u))
  have hγ_on_σ : ∀ s ∈ Icc a b, γ (σ s 0) = spatialPart4 (σ s) := by
    intro s hs
    have hu_mem : σ s 0 ∈ Icc u₁ u₂ :=
      ⟨hσ0_mono ⟨le_rfl, hσ.le_ab⟩ hs hs.1, hσ0_mono hs ⟨hσ.le_ab, le_rfl⟩ hs.2⟩
    obtain ⟨hsof_mem, hsof_0⟩ := hs_of_props (σ s 0) hu_mem
    dsimp only [γ]
    rcases le_total (s_of (σ s 0)) s with hle | hge
    · have hbd := hsp_lip_u _ _ hsof_mem.1 hle hs.2
      rw [hsof_0, sub_self, mul_zero] at hbd
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp hbd)).symm
    · have hbd := hsp_lip_u _ _ hs.1 hge hsof_mem.2
      rw [hsof_0, sub_self, mul_zero] at hbd
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hbd)
  have hγ_lip : LipschitzOnWith 2 γ (Icc u₁ u₂) := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_
    obtain ⟨hs₁_mem, hs₁_0⟩ := hs_of_props r₁ hr₁
    obtain ⟨hs₂_mem, hs₂_0⟩ := hs_of_props r₂ hr₂
    rw [dist_eq_norm, NNReal.coe_ofNat]
    rcases le_total (s_of r₁) (s_of r₂) with hle | hge
    · have hbd := hsp_lip_u _ _ hs₁_mem.1 hle hs₂_mem.2
      have h0 : 0 ≤ r₂ - r₁ := by
        rw [← hs₁_0, ← hs₂_0]; exact (hinc _ _ hs₁_mem.1 hle hs₂_mem.2).1
      rw [norm_sub_rev]
      calc ‖γ r₂ - γ r₁‖ ≤ 2 * (r₂ - r₁) := by simpa only [γ, hs₁_0, hs₂_0] using hbd
        _ = 2 * dist r₁ r₂ := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h0]
    · have hbd := hsp_lip_u _ _ hs₂_mem.1 hge hs₁_mem.2
      have h0 : 0 ≤ r₁ - r₂ := by
        rw [← hs₁_0, ← hs₂_0]; exact (hinc _ _ hs₂_mem.1 hge hs₁_mem.2).1
      calc ‖γ r₁ - γ r₂‖ ≤ 2 * (r₁ - r₂) := by simpa only [γ, hs₁_0, hs₂_0] using hbd
        _ = 2 * dist r₁ r₂ := by rw [Real.dist_eq, abs_of_nonneg h0]
  have hγ_maps_img : ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ σ '' Icc a b := by
    intro u hu
    obtain ⟨hs_mem, hs_0⟩ := hs_of_props u hu
    refine ⟨s_of u, hs_mem, ?_⟩
    dsimp only [γ]
    have h1 := mkSpacetimePt4_eta (σ (s_of u))
    rw [hs_0] at h1
    exact h1.symm
  have hγ_maps_Ω : ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ Ω := by
    intro u hu
    obtain ⟨s, hs_mem, heq⟩ := hγ_maps_img u hu
    rw [← heq]; exact hσ.maps_to s hs_mem
  -- Spatial quadratic speed bound `(γ'(u))ᵀ H(u, γ(u)) (γ'(u)) ≤ 1` a.e. on `(u₁, u₂)`:
  obtain ⟨hγ_diff_ae, _⟩ := lipschitzOnWith_vec3_ftc hu12 hγ_lip
  have hspeed_ae : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁ u₂ →
      let w : Fin 3 → ℝ := fun i => deriv (fun r => γ r i) u
      dotProduct w ((admSpatialBlock4 g (mkSpacetimePt4 u (γ u))).mulVec w) ≤ 1 := by
    filter_upwards [hγ_diff_ae] with u₀ hdiff₀ hu₀
    obtain ⟨_, hcoord₀⟩ := hdiff₀ hu₀
    let w : Fin 3 → ℝ := fun i => deriv (fun r => γ r i) u₀
    let z₀ : SpacetimePt4 := mkSpacetimePt4 u₀ (γ u₀)
    have hz₀_Ω : z₀ ∈ Ω := hγ_maps_Ω u₀ (Ioo_subset_Icc_self hu₀)
    let H₀ : Matrix (Fin 3) (Fin 3) ℝ := admSpatialBlock4 g z₀
    have hH₀_sym : H₀.IsSymm := by
      ext i j
      dsimp only [H₀, admSpatialBlock4, Matrix.transpose_apply, Matrix.of_apply]
      exact (hsym z₀ hz₀_Ω).apply (spatialIdx4 i) (spatialIdx4 j)
    let Q₀ : ℝ := dotProduct w (H₀.mulVec w)
    change Q₀ ≤ 1
    by_cases hQ0 : Q₀ ≤ 0
    · linarith
    · have hQ_pos : 0 < Q₀ := not_le.mp hQ0
      -- Show `Q₀ ≤ (1 + ε) * √Q₀` for every `ε > 0`:
      suffices hfor_eps : ∀ ε : ℝ, 0 < ε → Q₀ ≤ (1 + ε) * Real.sqrt Q₀ by
        have hle1 : Q₀ ≤ Real.sqrt Q₀ := by
          by_contra hgt
          have hdiff_pos : 0 < Q₀ - Real.sqrt Q₀ := sub_pos.mpr (not_le.mp hgt)
          have hsqrt_pos : 0 < Real.sqrt Q₀ := Real.sqrt_pos.mpr hQ_pos
          let ε := (Q₀ - Real.sqrt Q₀) / (2 * Real.sqrt Q₀)
          have hε_pos : 0 < ε := div_pos hdiff_pos (by positivity)
          have h1 := hfor_eps ε hε_pos
          have halg : (1 + ε) * Real.sqrt Q₀ = Real.sqrt Q₀ + (Q₀ - Real.sqrt Q₀) / 2 := by
            dsimp only [ε]; field_simp [hsqrt_pos.ne']
          linarith
        have hsq := mul_le_mul hle1 hle1 hQ_pos.le (Real.sqrt_nonneg Q₀)
        rw [Real.mul_self_sqrt hQ_pos.le] at hsq
        nlinarith [hQ_pos, hsq]
      intro ε hε_pos
      let ξ : Fin 3 → ℝ := H₀.mulVec w
      -- Continuity of `H(z)` at `z₀ ∈ Ω` gives `δ_z > 0` so `z ∈ Ω ∩ ball z₀ δ_z ⟹ |H(z) - H₀| ≤ (99/200) * ε`:
      let η_m : ℝ := (99 / 100 : ℝ) * ((1 + ε) ^ 2 - 1) / 9
      have hηm_pos : 0 < η_m := by
        dsimp only [η_m]
        have : 1 < (1 + ε) ^ 2 := by nlinarith
        positivity
      have hH_cont_all : ∀ i j : Fin 3,
          ∀ᶠ z in nhdsWithin z₀ Ω, |admSpatialBlock4 g z i j - H₀ i j| < η_m := by
        intro i j
        have hc := (hg_cont i j z₀ hz₀_Ω).tendsto
        filter_upwards [hc (Metric.ball_mem_nhds (H₀ i j) hηm_pos)] with z hz
        simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using hz
      have hH_all : ∀ᶠ z in nhdsWithin z₀ Ω,
          ∀ i j : Fin 3, |admSpatialBlock4 g z i j - H₀ i j| < η_m := by
        rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact hH_cont_all i
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hH_all
      obtain ⟨δ_z, hδz_pos, hδz⟩ := hH_all
      -- For `0 < h < min (u₂ - u₀) (δ_z / 4)`, compare on `[s_of u₀, s_of (u₀ + h)]`:
      have hlim_lhs : Tendsto
          (fun h : ℝ => h⁻¹ * ∑ i : Fin 3, ξ i * (γ (u₀ + h) i - γ u₀ i))
          (𝓝[>] (0 : ℝ)) (nhds Q₀) := by
        have hsum_lim : Tendsto
            (fun h : ℝ => ∑ i : Fin 3, ξ i * (h⁻¹ * (γ (u₀ + h) i - γ u₀ i)))
            (𝓝[>] (0 : ℝ)) (nhds (∑ i : Fin 3, ξ i * w i)) := by
          refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
          simpa only [smul_eq_mul] using (hcoord₀ i).1.hasDerivAt.tendsto_slope_zero_right
        have hQ_eq : (∑ i : Fin 3, ξ i * w i) = Q₀ := by
          dsimp only [Q₀, ξ, dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (w i)]
        rw [← hQ_eq]
        refine hsum_lim.congr fun h => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      refine le_of_tendsto hlim_lhs ?_
      have hh_max_pos : 0 < min (u₂ - u₀) (δ_z / 4) :=
        lt_min (sub_pos.mpr hu₀.2) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hh_max_pos] with h hh
      have hh_pos : 0 < h := hh.1
      have hh_lt_u₂ : u₀ + h < u₂ := by linarith [hh.2, min_le_left (u₂ - u₀) (δ_z / 4)]
      have hh_lt_δ : 4 * h < δ_z := by linarith [hh.2, min_le_right (u₂ - u₀) (δ_z / 4)]
      have hu₀_ic : u₀ ∈ Icc u₁ u₂ := Ioo_subset_Icc_self hu₀
      have huh_ic : u₀ + h ∈ Icc u₁ u₂ := ⟨by linarith [hu₀.1, hh_pos], hh_lt_u₂.le⟩
      obtain ⟨hs₀_ab, hs₀_0⟩ := hs_of_props u₀ hu₀_ic
      obtain ⟨hsh_ab, hsh_0⟩ := hs_of_props (u₀ + h) huh_ic
      have hs₀_le_sh : s_of u₀ ≤ s_of (u₀ + h) := by
        by_contra hgt
        have hm := hσ0_mono hsh_ab hs₀_ab (not_le.mp hgt).le
        linarith [hs₀_0, hsh_0, hh_pos]
      have hsub_h : Icc (s_of u₀) (s_of (u₀ + h)) ⊆ Icc a b :=
        Icc_subset_Icc hs₀_ab.1 hsh_ab.2
      obtain ⟨_, hftc_h⟩ := lipschitzOnWith_spacetimePt4_ftc hs₀_le_sh (hlip.mono hsub_h)
      -- Pointwise bound `|∑ i, ξ i * x'_i(s)| ≤ (1 + ε) * √Q₀ * u'(s)` a.e. on `(s_of u₀, s_of (u₀ + h))`:
      have hae_h : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo (s_of u₀) (s_of (u₀ + h)) →
          |∑ i : Fin 3, ξ i * deriv (fun r => σ r (spatialIdx4 i)) s| ≤
            (1 + ε) * Real.sqrt Q₀ * deriv (fun r => σ r 0) s := by
        filter_upwards [hσ.ae_causal] with s hcas hs_ioo
        have hs_ab : s ∈ Ioo a b :=
          ⟨lt_of_le_of_lt hs₀_ab.1 hs_ioo.1, lt_of_lt_of_le hs_ioo.2 hsh_ab.2⟩
        obtain ⟨hq, hv0_pos⟩ := hcas hs_ab
        have hzs_Ω : σ s ∈ Ω := hσ.maps_to s (Ioo_subset_Icc_self hs_ab)
        -- Show `dist (σ s) z₀ < δ_z`:
        have hσs0_bounds : u₀ ≤ σ s 0 ∧ σ s 0 ≤ u₀ + h :=
          ⟨hs₀_0 ▸ hσ0_mono hs₀_ab (Ioo_subset_Icc_self hs_ab) hs_ioo.1.le,
           hsh_0 ▸ hσ0_mono (Ioo_subset_Icc_self hs_ab) hsh_ab hs_ioo.2.le⟩
        have hsp_dist : ‖spatialPart4 (σ s) - γ u₀‖ ≤ 2 * h := by
          dsimp only [γ]
          calc ‖spatialPart4 (σ s) - spatialPart4 (σ (s_of u₀))‖
              ≤ 2 * (σ s 0 - σ (s_of u₀) 0) :=
                hsp_lip_u _ _ hs₀_ab.1 hs_ioo.1.le (Ioo_subset_Icc_self hs_ab).2
            _ ≤ 2 * h := by rw [hs₀_0]; linarith [hσs0_bounds.2]
        have hdist_z : dist (σ s) z₀ < δ_z := by
          rw [dist_eq_norm]
          have hsq : ‖σ s - z₀‖ ^ 2 ≤ (3 * h) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            have h0_sq : ‖(σ s - z₀) 0‖ ^ 2 ≤ h ^ 2 := by
              dsimp only [z₀]
              rw [PiLp.sub_apply, mkSpacetimePt4_zero, Real.norm_eq_abs]
              have habs : |σ s 0 - u₀| ≤ h := by
                rw [abs_le]; exact ⟨by linarith [hσs0_bounds.1, hh_pos], by linarith [hσs0_bounds.2]⟩
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            have hsp_sq : ‖(σ s - z₀) 1‖ ^ 2 + ‖(σ s - z₀) 2‖ ^ 2 + ‖(σ s - z₀) 3‖ ^ 2 =
                ‖spatialPart4 (σ s) - γ u₀‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
              rfl
            have hsp_sq_le : ‖spatialPart4 (σ s) - γ u₀‖ ^ 2 ≤ (2 * h) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hsp_dist 2
            nlinarith [h0_sq, hsp_sq, hsp_sq_le, hh_pos]
          have hle3 : ‖σ s - z₀‖ ≤ 3 * h := by nlinarith [norm_nonneg (σ s - z₀), hh_pos, hsq]
          linarith [hle3, hh_lt_δ, hh_pos]
        have hH_diff := hδz hdist_z hzs_Ω
        -- Quadratic comparison `v_spᵀ H₀ v_sp ≤ (1 + ε)² * v_spᵀ H(σ s) v_sp`:
        let v_sp : Fin 3 → ℝ := fun i => deriv (fun r => σ r (spatialIdx4 i)) s
        let v_sp_vec : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm v_sp
        have hv_norm_sq : ‖v_sp_vec‖ ^ 2 = ∑ i : Fin 3, (v_sp i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
        obtain ⟨hquad_s, hwbds_s, _⟩ :=
          sync_near_mink_spatial_bounds (hsync (σ s) hzs_Ω) (hnear (σ s) hzs_Ω)
        have hv_Hs_le : dotProduct v_sp ((admSpatialBlock4 g (σ s)).mulVec v_sp) ≤
            (deriv (fun r => σ r 0) s) ^ 2 := by
          have hq_eq := hquad_s (fun μ => deriv (fun r => σ r μ) s)
          linarith [hq, hq_eq]
        have hv_Hs_ge : (99 / 100 : ℝ) * (∑ i : Fin 3, (v_sp i) ^ 2) ≤
            dotProduct v_sp ((admSpatialBlock4 g (σ s)).mulVec v_sp) := by
          have h1 := (hwbds_s v_sp_vec).1
          rwa [hv_norm_sq] at h1
        have hH0_sub_Hs :
            dotProduct v_sp (H₀.mulVec v_sp) -
              dotProduct v_sp ((admSpatialBlock4 g (σ s)).mulVec v_sp) ≤
            9 * η_m * (∑ i : Fin 3, (v_sp i) ^ 2) := by
          let S_v := ∑ i : Fin 3, (v_sp i) ^ 2
          have hSv_nn : 0 ≤ S_v := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hdq : dotProduct v_sp (H₀.mulVec v_sp) -
              dotProduct v_sp ((admSpatialBlock4 g (σ s)).mulVec v_sp) =
              ∑ i : Fin 3, ∑ j : Fin 3,
                (v_sp i * v_sp j) * (H₀ i j - admSpatialBlock4 g (σ s) i j) := by
            dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_three]; ring
          rw [hdq]
          calc ∑ i : Fin 3, ∑ j : Fin 3,
                  (v_sp i * v_sp j) * (H₀ i j - admSpatialBlock4 g (σ s) i j)
              ≤ ∑ i : Fin 3, ∑ j : Fin 3,
                  |v_sp i * v_sp j| * |admSpatialBlock4 g (σ s) i j - H₀ i j| := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                have h1 := le_abs_self ((v_sp i * v_sp j) * (H₀ i j - admSpatialBlock4 g (σ s) i j))
                rwa [abs_mul, abs_sub_comm] at h1
            _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, S_v * η_m := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                have hi : (v_sp i) ^ 2 ≤ S_v :=
                  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
                have hj : (v_sp j) ^ 2 ≤ S_v :=
                  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
                have hij : |v_sp i * v_sp j| ≤ S_v := by
                  rw [abs_le]
                  exact ⟨by nlinarith [sq_nonneg (v_sp i + v_sp j)],
                         by nlinarith [sq_nonneg (v_sp i - v_sp j)]⟩
                exact mul_le_mul hij (hH_diff i j).le (abs_nonneg _) hSv_nn
            _ = 9 * η_m * S_v := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        have hv_H0_le : dotProduct v_sp (H₀.mulVec v_sp) ≤
            (1 + ε) ^ 2 * (deriv (fun r => σ r 0) s) ^ 2 := by
          have h9 : 9 * η_m * (∑ i : Fin 3, (v_sp i) ^ 2) =
              ((1 + ε) ^ 2 - 1) * ((99 / 100 : ℝ) * ∑ i : Fin 3, (v_sp i) ^ 2) := by
            dsimp only [η_m]; ring
          have h1eps : 0 ≤ (1 + ε) ^ 2 - 1 := by nlinarith
          have hstep := mul_le_mul_of_nonneg_left hv_Hs_ge h1eps
          nlinarith [hH0_sub_Hs, h9, hstep, hv_Hs_le, h1eps]
        -- Cauchy-Schwarz for symmetric positive-semidefinite `H₀`: `(∑ ξ_i v_i)² ≤ Q₀ * (v_spᵀ H₀ v_sp)`:
        have hcs_H0 : (∑ i : Fin 3, ξ i * v_sp i) ^ 2 ≤ Q₀ * dotProduct v_sp (H₀.mulVec v_sp) := by
          let P_val := ∑ i : Fin 3, ξ i * v_sp i
          -- Evaluate `0 ≤ (P_val • w - Q₀ • v_sp)ᵀ H₀ (P_val • w - Q₀ • v_sp)`!
          let u_vec : Fin 3 → ℝ := fun i => P_val * w i - Q₀ * v_sp i
          let u_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm u_vec
          have hu_nn : 0 ≤ dotProduct u_vec (H₀.mulVec u_vec) := by
            obtain ⟨_, hwb0, _⟩ := sync_near_mink_spatial_bounds (hsync z₀ hz₀_Ω) (hnear z₀ hz₀_Ω)
            exact le_trans (by positivity) (hwb0 u_euc).1
          have hexp : dotProduct u_vec (H₀.mulVec u_vec) =
              Q₀ * (Q₀ * dotProduct v_sp (H₀.mulVec v_sp) - P_val ^ 2) := by
            have hsym01 : H₀ 1 0 = H₀ 0 1 := hH₀_sym.apply 0 1
            have hsym02 : H₀ 2 0 = H₀ 0 2 := hH₀_sym.apply 0 2
            have hsym12 : H₀ 2 1 = H₀ 1 2 := hH₀_sym.apply 1 2
            dsimp only [u_vec, Q₀, P_val, ξ, dotProduct, Matrix.mulVec]
            simp only [Fin.sum_univ_three, hsym01, hsym02, hsym12]
            ring
          rw [hexp] at hu_nn
          nlinarith [hQ_pos, hu_nn]
        have hsq_final : (∑ i : Fin 3, ξ i * v_sp i) ^ 2 ≤
            ((1 + ε) * Real.sqrt Q₀ * deriv (fun r => σ r 0) s) ^ 2 := by
          calc (∑ i : Fin 3, ξ i * v_sp i) ^ 2
              ≤ Q₀ * ((1 + ε) ^ 2 * (deriv (fun r => σ r 0) s) ^ 2) :=
                le_trans hcs_H0 (mul_le_mul_of_nonneg_left hv_H0_le hQ_pos.le)
            _ = ((1 + ε) * Real.sqrt Q₀ * deriv (fun r => σ r 0) s) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hQ_pos.le]; ring
        have hrhs_nn : 0 ≤ (1 + ε) * Real.sqrt Q₀ * deriv (fun r => σ r 0) s := by
          have := Real.sqrt_nonneg Q₀; positivity
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_final hrhs_nn)
      -- Integrate from `s_of u₀` to `s_of (u₀ + h)` and divide by `h`:
      have hsum_int : ∑ i : Fin 3, ξ i * (γ (u₀ + h) i - γ u₀ i) =
          ∫ s in (s_of u₀)..(s_of (u₀ + h)),
            ∑ i : Fin 3, ξ i * deriv (fun r => σ r (spatialIdx4 i)) s := by
        have hi_eq : ∀ i : Fin 3,
            ξ i * (γ (u₀ + h) i - γ u₀ i) =
              ∫ s in (s_of u₀)..(s_of (u₀ + h)),
                ξ i * deriv (fun r => σ r (spatialIdx4 i)) s := by
          intro i
          dsimp only [γ]
          have h1 := (hftc_h (spatialIdx4 i)).2
          have hsp_eq : ∀ z : SpacetimePt4, spatialPart4 z i = z (spatialIdx4 i) := fun _ => rfl
          rw [hsp_eq, hsp_eq, ← h1, ← intervalIntegral.integral_const_mul]
        simp_rw [hi_eq]
        exact (intervalIntegral.integral_finsetSum fun i _ =>
          (hftc_h (spatialIdx4 i)).1.const_mul (ξ i)).symm
      have hint_lhs : IntervalIntegrable
          (fun s => ∑ i : Fin 3, ξ i * deriv (fun r => σ r (spatialIdx4 i)) s)
          volume (s_of u₀) (s_of (u₀ + h)) :=
        IntervalIntegrable.sum Finset.univ fun i _ =>
          (hftc_h (spatialIdx4 i)).1.const_mul (ξ i)
      have hint_rhs : IntervalIntegrable
          (fun s => (1 + ε) * Real.sqrt Q₀ * deriv (fun r => σ r 0) s)
          volume (s_of u₀) (s_of (u₀ + h)) :=
        (hftc_h 0).1.const_mul _
      have hint_le : (∫ s in (s_of u₀)..(s_of (u₀ + h)),
          ∑ i : Fin 3, ξ i * deriv (fun r => σ r (spatialIdx4 i)) s) ≤
          (1 + ε) * Real.sqrt Q₀ * h := by
        have hrhs_val : (∫ s in (s_of u₀)..(s_of (u₀ + h)),
            (1 + ε) * Real.sqrt Q₀ * deriv (fun r => σ r 0) s) =
            (1 + ε) * Real.sqrt Q₀ * h := by
          rw [intervalIntegral.integral_const_mul, (hftc_h 0).2, hsh_0, hs₀_0]
          ring
        rw [← hrhs_val, intervalIntegral.integral_of_le hs₀_le_sh,
          intervalIntegral.integral_of_le hs₀_le_sh]
        refine integral_mono_ae hint_lhs.1 hint_rhs.1 ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
        have hne_sh : ∀ᵐ s : ℝ ∂volume, s ≠ s_of (u₀ + h) := by simp [ae_iff, measure_singleton]
        filter_upwards [hae_h, hne_sh] with s hbd hne hs_ioc
        exact le_trans (le_abs_self _) (hbd ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hne⟩)
      rw [hsum_int]
      have hm := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hh_pos).le
      have hcancel : h⁻¹ * ((1 + ε) * Real.sqrt Q₀ * h) = (1 + ε) * Real.sqrt Q₀ := by
        field_simp [hh_pos.ne']
      rwa [hcancel] at hm
  refine ⟨γ, {
    le_u := hu12
    maps_to := hγ_maps_Ω
    lipschitz := hγ_lip
    ae_spatial_speed := hspeed_ae
  }, hγ_on_σ a ⟨le_rfl, hσ.le_ab⟩, hγ_on_σ b ⟨hσ.le_ab, le_rfl⟩, hγ_on_σ, hγ_maps_img⟩


/-! ### 2B. Arzelà–Ascoli for Synchronous Causal Curves & Thickened Patch `P` -/

set_option maxHeartbeats 800000 in
/-- **Arzelà–Ascoli Compactness & Causal Closure for Approximate Synchronous Time Curves
(`arzela_ascoli_approxSyncTimeCausal4`)**:
Given a sequence of `3`-Lipschitz spatial curves `γ_seq n : ℝ → Vec3` on `[a_lo, b_hi]` whose
active subintervals `[u₁_seq n, u₂_seq n] ⊆ [a_lo, b_hi]` map into a compact set `K ⊆ SpacetimePt4`
(where `g` is synchronous, symmetric, continuous, and within `1 / 100` of `etaMat4`) and satisfy
the approximate quadratic spatial speed bound `wᵀ H(u, γ_n u) w ≤ 1 + η_seq n` a.e. with
`0 ≤ η_seq n → 0`, there exists a strictly increasing index map `φ : ℕ → ℕ`, limit endpoints
`u₁_star ≤ u₂_star` in `[a_lo, b_hi]`, and a `3`-Lipschitz limit curve `γ_star : ℝ → Vec3` on
`[a_lo, b_hi]` such that `γ_seq ∘ φ → γ_star` uniformly on `[a_lo, b_hi]` and `γ_star` is an exact
`IsSyncTimeCausalCurve4 g K u₁_star u₂_star γ_star`. -/
theorem arzela_ascoli_approxSyncTimeCausal4 {g : Sym2Field4} {K : Set SpacetimePt4}
    (hK : IsCompact K)
    (hsync : ∀ z ∈ K, g z 0 0 = -1 ∧
      ∀ i : Fin 3, g z 0 (spatialIdx4 i) = 0 ∧ g z (spatialIdx4 i) 0 = 0)
    (hsym : ∀ z ∈ K, (g z).IsSymm)
    (hnear : ∀ z ∈ K, matL1Norm4 (g z - etaMat4) ≤ 1 / 100)
    (hg_cont : ∀ i j : Fin 3, ContinuousOn (fun z => admSpatialBlock4 g z i j) K)
    {a_lo b_hi : ℝ} (hab : a_lo ≤ b_hi)
    {u₁_seq u₂_seq η_seq : ℕ → ℝ} {γ_seq : ℕ → ℝ → Vec3}
    (hu_range : ∀ n : ℕ, a_lo ≤ u₁_seq n ∧ u₁_seq n ≤ u₂_seq n ∧ u₂_seq n ≤ b_hi)
    (_hη_nn : ∀ n : ℕ, 0 ≤ η_seq n)
    (hη_tend : Tendsto η_seq atTop (nhds 0))
    (hlip : ∀ n : ℕ, LipschitzOnWith 3 (γ_seq n) (Icc a_lo b_hi))
    (hmaps_K : ∀ n : ℕ, ∀ u ∈ Icc (u₁_seq n) (u₂_seq n),
      mkSpacetimePt4 u (γ_seq n u) ∈ K)
    (hspeed : ∀ n : ℕ, ∀ᵐ u : ℝ ∂volume, u ∈ Ioo (u₁_seq n) (u₂_seq n) →
      let w : Fin 3 → ℝ := fun i => deriv (fun r => γ_seq n r i) u
      dotProduct w ((admSpatialBlock4 g (mkSpacetimePt4 u (γ_seq n u))).mulVec w) ≤
        1 + η_seq n) :
    ∃ (φ : ℕ → ℕ) (u₁_star u₂_star : ℝ) (γ_star : ℝ → Vec3),
      StrictMono φ ∧
      a_lo ≤ u₁_star ∧ u₁_star ≤ u₂_star ∧ u₂_star ≤ b_hi ∧
      Tendsto (u₁_seq ∘ φ) atTop (nhds u₁_star) ∧
      Tendsto (u₂_seq ∘ φ) atTop (nhds u₂_star) ∧
      LipschitzOnWith 3 γ_star (Icc a_lo b_hi) ∧
      (∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ u ∈ Icc a_lo b_hi,
        ‖γ_seq (φ k) u - γ_star u‖ < ε) ∧
      IsSyncTimeCausalCurve4 g K u₁_star u₂_star γ_star := by
  -- Step 1: Uniform spatial norm bound `R_max` on `Icc a_lo b_hi` from `hK` + `3`-Lipschitzness.
  obtain ⟨B_K, hBK⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R_max : ℝ := max B_K 0 + 3 * (b_hi - a_lo)
  have hR_nn : 0 ≤ R_max := by dsimp only [R_max]; linarith [le_max_right B_K 0]
  have hsp_le_pt : ∀ (u : ℝ) (x : Vec3), ‖x‖ ≤ ‖mkSpacetimePt4 u x‖ := by
    intro u x
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_three]
    have h0 : 0 ≤ ‖(mkSpacetimePt4 u x) 0‖ ^ 2 := sq_nonneg _
    have h1 : (mkSpacetimePt4 u x) 1 = x 0 := rfl
    have h2 : (mkSpacetimePt4 u x) 2 = x 1 := rfl
    have h3 : (mkSpacetimePt4 u x) 3 = x 2 := rfl
    rw [h1, h2, h3]; linarith
  have hγ_bd : ∀ (n : ℕ), ∀ u ∈ Icc a_lo b_hi,
      γ_seq n u ∈ Metric.closedBall (0 : Vec3) R_max := by
    intro n u hu
    obtain ⟨hu1, hu12, hu2⟩ := hu_range n
    have hz1_K : mkSpacetimePt4 (u₁_seq n) (γ_seq n (u₁_seq n)) ∈ K :=
      hmaps_K n (u₁_seq n) ⟨le_rfl, hu12⟩
    have hnorm1 : ‖γ_seq n (u₁_seq n)‖ ≤ max B_K 0 := by
      have h2 : ‖mkSpacetimePt4 (u₁_seq n) (γ_seq n (u₁_seq n))‖ ≤ B_K := by
        simpa [norm_norm] using hBK _ hz1_K
      exact le_trans (hsp_le_pt _ _) (le_trans h2 (le_max_left _ _))
    have hlip_d : ‖γ_seq n u - γ_seq n (u₁_seq n)‖ ≤ 3 * (b_hi - a_lo) := by
      have hd := (hlip n).norm_sub_le hu ⟨hu1, le_trans hu12 hu2⟩
      have habs : |u - u₁_seq n| ≤ b_hi - a_lo := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      calc ‖γ_seq n u - γ_seq n (u₁_seq n)‖
          ≤ (3 : NNReal) * dist u (u₁_seq n) := hd
        _ = 3 * |u - u₁_seq n| := by rw [Real.dist_eq]; norm_cast
        _ ≤ 3 * (b_hi - a_lo) := by linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖γ_seq n u‖ ≤ ‖γ_seq n (u₁_seq n)‖ + ‖γ_seq n u - γ_seq n (u₁_seq n)‖ := by
      calc ‖γ_seq n u‖ = ‖γ_seq n (u₁_seq n) + (γ_seq n u - γ_seq n (u₁_seq n))‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    dsimp only [R_max]; linarith
  -- Step 2: Diagonal subsequence extraction on `(Icc a_lo b_hi × Icc a_lo b_hi) × (ℚ → closedBall 0 R_max)`.
  let clampR : ℝ → ℝ := fun y => max a_lo (min b_hi y)
  have hclampR_mem : ∀ y : ℝ, clampR y ∈ Icc a_lo b_hi := fun y =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclampR_nonexp : ∀ u ∈ Icc a_lo b_hi, ∀ y : ℝ, |clampR y - u| ≤ |y - u| := by
    intro u hu y
    dsimp only [clampR]
    rcases le_total b_hi y with hby | hyb
    · rw [min_eq_left hby, max_eq_right hab]
      rw [abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg (by linarith [hu.2, hby])]
      linarith [hu.2, hby]
    · rw [min_eq_right hyb]
      rcases le_total a_lo y with hay | hya
      · rw [max_eq_right hay]
      · rw [max_eq_left hya]
        rw [abs_of_nonpos (by linarith [hu.1]), abs_of_nonpos (by linarith [hu.1, hya])]
        linarith [hu.1, hya]
  let clampIcc : ℚ → ℝ := fun q => clampR (q : ℝ)
  have hclamp_mem : ∀ q : ℚ, clampIcc q ∈ Icc a_lo b_hi := fun q => hclampR_mem (q : ℝ)
  let K_prod : Set ((ℝ × ℝ) × (ℚ → Vec3)) :=
    (Icc a_lo b_hi ×ˢ Icc a_lo b_hi) ×ˢ
      (Set.univ.pi fun _ : ℚ => Metric.closedBall (0 : Vec3) R_max)
  have hKprod_comp : IsCompact K_prod :=
    (isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_univ_pi fun _ : ℚ => isCompact_closedBall (0 : Vec3) R_max)
  let F_seq : ℕ → (ℝ × ℝ) × (ℚ → Vec3) :=
    fun n => ((u₁_seq n, u₂_seq n), fun q : ℚ => γ_seq n (clampIcc q))
  have hF_mem : ∀ n : ℕ, F_seq n ∈ K_prod := fun n => by
    obtain ⟨hu1, hu12, hu2⟩ := hu_range n
    exact ⟨⟨⟨hu1, le_trans hu12 hu2⟩, ⟨le_trans hu1 hu12, hu2⟩⟩,
      fun q _ => hγ_bd n (clampIcc q) (hclamp_mem q)⟩
  obtain ⟨⟨⟨u₁_star, u₂_star⟩, f_rat⟩, hlim_mem, φ, hφ_mono, hF_tend⟩ :=
    hKprod_comp.tendsto_subseq hF_mem
  have hu1_tend : Tendsto (u₁_seq ∘ φ) atTop (nhds u₁_star) :=
    (continuous_fst.comp continuous_fst).tendsto _ |>.comp hF_tend
  have hu2_tend : Tendsto (u₂_seq ∘ φ) atTop (nhds u₂_star) :=
    (continuous_snd.comp continuous_fst).tendsto _ |>.comp hF_tend
  have hrat_tend : ∀ q : ℚ, Tendsto (fun k : ℕ => γ_seq (φ k) (clampIcc q)) atTop (nhds (f_rat q)) :=
    fun q => ((continuous_apply q).comp continuous_snd).tendsto _ |>.comp hF_tend
  have hu1_lo : a_lo ≤ u₁_star := hlim_mem.1.1.1
  have hu2_hi : u₂_star ≤ b_hi := hlim_mem.1.2.2
  have hu12_star : u₁_star ≤ u₂_star :=
    le_of_tendsto_of_tendsto hu1_tend hu2_tend (Eventually.of_forall fun k => (hu_range (φ k)).2.1)
  -- Step 3: Uniform Cauchy property of `γ_seq (φ k)` on `Icc a_lo b_hi` and uniform limit `γ_star`.
  have hclamp_approx : ∀ u ∈ Icc a_lo b_hi, ∀ δ > 0, ∃ q : ℚ, |clampIcc q - u| < δ := by
    intro u hu δ hδ
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast u δ hδ
    rw [Real.dist_eq, abs_sub_comm] at hq
    exact ⟨q, lt_of_le_of_lt (hclampR_nonexp u hu (q : ℝ)) hq⟩
  have hunif_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N, ∀ u ∈ Icc a_lo b_hi,
      ‖γ_seq (φ k) u - γ_seq (φ j) u‖ < ε := by
    intro ε hε
    let δ := ε / 18
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨S_centers, _, hcov⟩ :=
      isCompact_Icc (a := a_lo) (b := b_hi).elim_nhds_subcover
        (fun x => Metric.ball x δ) (fun x _ => Metric.ball_mem_nhds x hδ_pos)
    have hq_for : ∀ x : ℝ, ∃ q : ℚ, |clampIcc q - clampR x| < δ :=
      fun x => hclamp_approx (clampR x) (hclampR_mem x) δ hδ_pos
    choose q_of hq_of using hq_for
    have hev_all : ∀ᶠ k : ℕ in atTop, ∀ x ∈ S_centers,
        ‖γ_seq (φ k) (clampIcc (q_of x)) - f_rat (q_of x)‖ < ε / 6 := by
      rw [eventually_all_finset S_centers]
      intro x _
      have ht := (hrat_tend (q_of x)).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 6))
      filter_upwards [ht] with k hk
      simpa only [Metric.mem_ball, dist_eq_norm] using hk
    rw [Filter.eventually_atTop] at hev_all
    obtain ⟨N, hN⟩ := hev_all
    refine ⟨N, fun k hk j hj u hu => ?_⟩
    obtain ⟨x, hx_S, hu_ball⟩ := Set.mem_iUnion₂.mp (hcov hu)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hu_ball
    have huxc : |clampR x - u| < δ := lt_of_le_of_lt (hclampR_nonexp u hu x) hu_ball
    let qx := q_of x
    have hu_q : |u - clampIcc qx| < 2 * δ := by
      have h1 := hq_of x
      rw [abs_sub_comm] at huxc h1
      linarith [abs_sub_le u (clampR x) (clampIcc qx), huxc, h1]
    have hlip_k : ‖γ_seq (φ k) u - γ_seq (φ k) (clampIcc qx)‖ ≤ 3 * (2 * δ) := by
      calc ‖γ_seq (φ k) u - γ_seq (φ k) (clampIcc qx)‖
          ≤ (3 : NNReal) * dist u (clampIcc qx) := (hlip (φ k)).norm_sub_le hu (hclamp_mem qx)
        _ = 3 * |u - clampIcc qx| := by rw [Real.dist_eq]; norm_cast
        _ ≤ 3 * (2 * δ) := by linarith
    have hlip_j : ‖γ_seq (φ j) (clampIcc qx) - γ_seq (φ j) u‖ ≤ 3 * (2 * δ) := by
      rw [norm_sub_rev]
      calc ‖γ_seq (φ j) u - γ_seq (φ j) (clampIcc qx)‖
          ≤ (3 : NNReal) * dist u (clampIcc qx) := (hlip (φ j)).norm_sub_le hu (hclamp_mem qx)
        _ = 3 * |u - clampIcc qx| := by rw [Real.dist_eq]; norm_cast
        _ ≤ 3 * (2 * δ) := by linarith
    have hmid : ‖γ_seq (φ k) (clampIcc qx) - γ_seq (φ j) (clampIcc qx)‖ < ε / 3 := by
      have hk1 := hN k hk x hx_S
      have hj1 := hN j hj x hx_S
      have htri : ‖γ_seq (φ k) (clampIcc qx) - γ_seq (φ j) (clampIcc qx)‖ ≤
          ‖γ_seq (φ k) (clampIcc qx) - f_rat qx‖ + ‖γ_seq (φ j) (clampIcc qx) - f_rat qx‖ := by
        rw [← norm_sub_rev (f_rat qx) (γ_seq (φ j) (clampIcc qx))]
        simpa using norm_add_le (γ_seq (φ k) (clampIcc qx) - f_rat qx)
          (f_rat qx - γ_seq (φ j) (clampIcc qx))
      linarith
    have htri_tot : ‖γ_seq (φ k) u - γ_seq (φ j) u‖ ≤
        ‖γ_seq (φ k) u - γ_seq (φ k) (clampIcc qx)‖ +
        ‖γ_seq (φ k) (clampIcc qx) - γ_seq (φ j) (clampIcc qx)‖ +
        ‖γ_seq (φ j) (clampIcc qx) - γ_seq (φ j) u‖ := by
      have h1 := norm_add_le (γ_seq (φ k) u - γ_seq (φ k) (clampIcc qx))
        (γ_seq (φ k) (clampIcc qx) - γ_seq (φ j) u)
      have h2 := norm_add_le (γ_seq (φ k) (clampIcc qx) - γ_seq (φ j) (clampIcc qx))
        (γ_seq (φ j) (clampIcc qx) - γ_seq (φ j) u)
      have heq1 : (γ_seq (φ k) u - γ_seq (φ k) (clampIcc qx)) +
          (γ_seq (φ k) (clampIcc qx) - γ_seq (φ j) u) = γ_seq (φ k) u - γ_seq (φ j) u := by abel
      have heq2 : (γ_seq (φ k) (clampIcc qx) - γ_seq (φ j) (clampIcc qx)) +
          (γ_seq (φ j) (clampIcc qx) - γ_seq (φ j) u) =
          γ_seq (φ k) (clampIcc qx) - γ_seq (φ j) u := by abel
      rw [heq1] at h1; rw [heq2] at h2
      linarith
    dsimp only [δ] at hlip_k hlip_j
    linarith
  have hpt_conv : ∀ u : ℝ, ∃ y : Vec3,
      (u ∈ Icc a_lo b_hi → Tendsto (fun k : ℕ => γ_seq (φ k) u) atTop (nhds y)) := by
    intro u
    by_cases hu : u ∈ Icc a_lo b_hi
    · have hcauchy : CauchySeq (fun k : ℕ => γ_seq (φ k) u) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hunif_cauchy ε hε
        exact ⟨N, fun k hk j hj => by rw [dist_eq_norm]; exact hN k hk j hj u hu⟩
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => False.elim (hu h)⟩
  choose γ_star hγ_star_tend using hpt_conv
  have hunif_tend : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ u ∈ Icc a_lo b_hi,
      ‖γ_seq (φ k) u - γ_star u‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hunif_cauchy (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk u hu => ?_⟩
    have ht_norm : Tendsto (fun j : ℕ => ‖γ_seq (φ k) u - γ_seq (φ j) u‖)
        atTop (nhds ‖γ_seq (φ k) u - γ_star u‖) :=
      ((tendsto_const_nhds.sub (hγ_star_tend u hu)).norm)
    have hle : ‖γ_seq (φ k) u - γ_star u‖ ≤ ε / 2 := by
      refine le_of_tendsto ht_norm ?_
      rw [Filter.eventually_atTop]
      exact ⟨N, fun j hj => (hN k hk j hj u hu).le⟩
    linarith
  have hγ_lip3 : LipschitzOnWith 3 γ_star (Icc a_lo b_hi) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    have ht : Tendsto (fun k : ℕ => dist (γ_seq (φ k) u) (γ_seq (φ k) v))
        atTop (nhds (dist (γ_star u) (γ_star v))) :=
      (hγ_star_tend u hu).dist (hγ_star_tend v hv)
    exact le_of_tendsto ht (Eventually.of_forall fun k => (hlip (φ k)).dist_le_mul u hu v hv)
  have hmk_norm_sub : ∀ (t₁ t₂ : ℝ) (x₁ x₂ : Vec3),
      ‖mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂‖ ≤ |t₁ - t₂| + ‖x₁ - x₂‖ := by
    intro t₁ t₂ x₁ x₂
    have hsq : ‖mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂‖ ^ 2 =
        (t₁ - t₂) ^ 2 + ‖x₁ - x₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_three]
      have h0 : (mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂) 0 = t₁ - t₂ := rfl
      have h1 : (mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂) 1 = (x₁ - x₂) 0 := rfl
      have h2 : (mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂) 2 = (x₁ - x₂) 1 := rfl
      have h3 : (mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂) 3 = (x₁ - x₂) 2 := rfl
      rw [h0, h1, h2, h3]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hnn : 0 ≤ |t₁ - t₂| + ‖x₁ - x₂‖ := by positivity
    rw [← sq_le_sq₀ (norm_nonneg _) hnn, hsq]
    nlinarith [abs_nonneg (t₁ - t₂), norm_nonneg (x₁ - x₂), sq_abs (t₁ - t₂)]
  -- Step 4: `mkSpacetimePt4 u (γ_star u) ∈ K` on `Icc u₁_star u₂_star`.
  have hγ_maps_K : ∀ u ∈ Icc u₁_star u₂_star, mkSpacetimePt4 u (γ_star u) ∈ K := by
    intro u hu
    have hu_ab : u ∈ Icc a_lo b_hi := ⟨le_trans hu1_lo hu.1, le_trans hu.2 hu2_hi⟩
    let u_k : ℕ → ℝ := fun k => max (u₁_seq (φ k)) (min (u₂_seq (φ k)) u)
    have huk_mem : ∀ k : ℕ, u_k k ∈ Icc (u₁_seq (φ k)) (u₂_seq (φ k)) := fun k =>
      ⟨le_max_left _ _, max_le (hu_range (φ k)).2.1 (min_le_left _ _)⟩
    have huk_ab : ∀ k : ℕ, u_k k ∈ Icc a_lo b_hi := fun k =>
      ⟨le_trans (hu_range (φ k)).1 (huk_mem k).1, le_trans (huk_mem k).2 (hu_range (φ k)).2.2⟩
    have huk_tend : Tendsto u_k atTop (nhds u) := by
      have ht := hu1_tend.max (hu2_tend.min (tendsto_const_nhds (x := u)))
      have heq : max u₁_star (min u₂_star u) = u := by
        rw [min_eq_right hu.2, max_eq_right hu.1]
      rwa [heq] at ht
    have hγuk_tend : Tendsto (fun k : ℕ => γ_seq (φ k) (u_k k)) atTop (nhds (γ_star u)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev1 := (huk_tend.eventually (Metric.ball_mem_nhds u (by positivity : 0 < ε / 6)))
      have hev2 := hunif_tend (ε / 2) (half_pos hε)
      filter_upwards [hev1, hev2] with k hk1 hk2
      rw [Real.dist_eq] at hk1
      rw [dist_eq_norm]
      have hlip_uk : ‖γ_seq (φ k) (u_k k) - γ_seq (φ k) u‖ ≤ 3 * |u_k k - u| := by
        calc ‖γ_seq (φ k) (u_k k) - γ_seq (φ k) u‖
            ≤ (3 : NNReal) * dist (u_k k) u := (hlip (φ k)).norm_sub_le (huk_ab k) hu_ab
          _ = 3 * |u_k k - u| := by rw [Real.dist_eq]; norm_cast
      have htri : ‖γ_seq (φ k) (u_k k) - γ_star u‖ ≤
          ‖γ_seq (φ k) (u_k k) - γ_seq (φ k) u‖ + ‖γ_seq (φ k) u - γ_star u‖ := by
        simpa using norm_add_le (γ_seq (φ k) (u_k k) - γ_seq (φ k) u) (γ_seq (φ k) u - γ_star u)
      linarith [hk2 u hu_ab]
    have hpt_tend : Tendsto (fun k : ℕ => mkSpacetimePt4 (u_k k) (γ_seq (φ k) (u_k k)))
        atTop (nhds (mkSpacetimePt4 u (γ_star u))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun k : ℕ => |u_k k - u| + ‖γ_seq (φ k) (u_k k) - γ_star u‖)
          atTop (nhds 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp huk_tend).add
          (tendsto_iff_norm_sub_tendsto_zero.mp hγuk_tend)
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun k => hmk_norm_sub (u_k k) u (γ_seq (φ k) (u_k k)) (γ_star u)) h0
    exact hK.isClosed.mem_of_tendsto hpt_tend
      (Eventually.of_forall fun k => hmaps_K (φ k) (u_k k) (huk_mem k))
  -- Step 5: Exact spatial quadratic speed bound `(γ_star' u₀)ᵀ H(u₀, γ_star u₀) (γ_star' u₀) ≤ 1` a.e.
  have hγ_lip3_sub : LipschitzOnWith 3 γ_star (Icc u₁_star u₂_star) :=
    hγ_lip3.mono fun u hu => ⟨le_trans hu1_lo hu.1, le_trans hu.2 hu2_hi⟩
  obtain ⟨hγ_diff_ae, _⟩ := lipschitzOnWith_vec3_ftc hu12_star hγ_lip3_sub
  have hspeed_star : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁_star u₂_star →
      let w : Fin 3 → ℝ := fun i => deriv (fun r => γ_star r i) u
      dotProduct w ((admSpatialBlock4 g (mkSpacetimePt4 u (γ_star u))).mulVec w) ≤ 1 := by
    filter_upwards [hγ_diff_ae] with u₀ hdiff₀ hu₀
    obtain ⟨_, hcoord₀⟩ := hdiff₀ hu₀
    let w : Fin 3 → ℝ := fun i => deriv (fun r => γ_star r i) u₀
    let z₀ : SpacetimePt4 := mkSpacetimePt4 u₀ (γ_star u₀)
    have hz₀_K : z₀ ∈ K := hγ_maps_K u₀ (Ioo_subset_Icc_self hu₀)
    let H₀ : Matrix (Fin 3) (Fin 3) ℝ := admSpatialBlock4 g z₀
    have hH₀_sym : H₀.IsSymm := by
      ext i j
      change g z₀ (spatialIdx4 j) (spatialIdx4 i) = g z₀ (spatialIdx4 i) (spatialIdx4 j)
      exact (hsym z₀ hz₀_K).apply (spatialIdx4 i) (spatialIdx4 j)
    let Q₀ : ℝ := dotProduct w (H₀.mulVec w)
    change Q₀ ≤ 1
    by_cases hw0 : w = 0
    · dsimp only [Q₀]; rw [hw0, zero_dotProduct]; norm_num
    · let w_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm w
      have hQ_pos : 0 < Q₀ := by
        obtain ⟨_, hwb, _⟩ := sync_near_mink_spatial_bounds (hsync z₀ hz₀_K) (hnear z₀ hz₀_K)
        have hwe_ne : w_euc ≠ 0 := fun h => hw0 (by ext i; exact congrFun (congrArg WithLp.ofLp h) i)
        have hpos : 0 < (99 / 100 : ℝ) * ‖w_euc‖ ^ 2 :=
          mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hwe_ne))
        exact lt_of_lt_of_le hpos (hwb w_euc).1
      let ξ : Fin 3 → ℝ := H₀.mulVec w
      suffices hforall_eps : ∀ ε > 0, Q₀ ≤ (1 + ε) * Real.sqrt Q₀ by
        have hsqrt_le : Real.sqrt Q₀ ≤ 1 := by
          by_contra hnot
          have hgt : 1 < Real.sqrt Q₀ := lt_of_not_ge hnot
          let ε₀ := (Real.sqrt Q₀ - 1) / 2
          have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
          have h1 := hforall_eps ε₀ hε₀
          have hsqrt_pos : 0 < Real.sqrt Q₀ := Real.sqrt_pos.mpr hQ_pos
          have h2 : Q₀ = Real.sqrt Q₀ * Real.sqrt Q₀ := (Real.mul_self_sqrt hQ_pos.le).symm
          conv_lhs at h1 => rw [h2]
          have h3 : Real.sqrt Q₀ ≤ 1 + ε₀ := le_of_mul_le_mul_right h1 hsqrt_pos
          dsimp only [ε₀] at h3; linarith
        calc Q₀ = Real.sqrt Q₀ * Real.sqrt Q₀ := (Real.mul_self_sqrt hQ_pos.le).symm
          _ ≤ 1 * 1 := mul_le_mul hsqrt_le hsqrt_le (Real.sqrt_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      intro ε hε
      let η_m : ℝ := ε / 486
      have hηm_pos : 0 < η_m := by dsimp only [η_m]; positivity
      have hcont_at : ∀ i j : Fin 3,
          ∃ δ > 0, ∀ z ∈ K, dist z z₀ < δ → |admSpatialBlock4 g z i j - H₀ i j| < η_m := by
        intro i j
        exact Metric.continuousWithinAt_iff.mp ((hg_cont i j) z₀ hz₀_K) η_m hηm_pos
      choose δ_ij hδ_ij_pos hδ_ij_bd using hcont_at
      let S_idx : Finset (Fin 3 × Fin 3) := Finset.univ
      have hS_ne : S_idx.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
      let δ_m : ℝ := S_idx.inf' hS_ne (fun p => δ_ij p.1 p.2)
      have hδm_pos : 0 < δ_m :=
        (Finset.lt_inf'_iff hS_ne).mpr fun p _ => hδ_ij_pos p.1 p.2
      have hH_diff_all : ∀ z ∈ K, ‖z - z₀‖ < δ_m → ∀ i j : Fin 3,
          |admSpatialBlock4 g z i j - H₀ i j| < η_m := by
        intro z hz hd i j
        refine hδ_ij_bd i j z hz ?_
        rw [dist_eq_norm]
        exact lt_of_lt_of_le hd (Finset.inf'_le (f := fun p : Fin 3 × Fin 3 => δ_ij p.1 p.2)
          (Finset.mem_univ (i, j)))
      have hsl_sum : Tendsto
          (fun h : ℝ => h⁻¹ * (∑ i : Fin 3, ξ i * (γ_star (u₀ + h) i - γ_star u₀ i)))
          (𝓝[>] (0 : ℝ)) (𝓝 Q₀) := by
        have hsum_eq : (fun h : ℝ => h⁻¹ * (∑ i : Fin 3, ξ i * (γ_star (u₀ + h) i - γ_star u₀ i))) =
            fun h : ℝ => ∑ i : Fin 3, ξ i * (h⁻¹ • (γ_star (u₀ + h) i - γ_star u₀ i)) := by
          ext h; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          simp only [smul_eq_mul]; ring
        rw [hsum_eq]
        have hQ_eq : Q₀ = ∑ i : Fin 3, ξ i * w i := by
          dsimp only [Q₀, ξ, dotProduct]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hQ_eq]
        refine tendsto_finsetSum Finset.univ fun i _ => ?_
        exact tendsto_const_nhds.mul (hcoord₀ i).1.hasDerivAt.tendsto_slope_zero_right
      refine le_of_tendsto hsl_sum ?_
      let h_max : ℝ := min ((u₀ - u₁_star) / 2) (min ((u₂_star - u₀) / 3) (δ_m / 12))
      have hhmax_pos : 0 < h_max :=
        lt_min (by linarith [hu₀.1]) (lt_min (by linarith [hu₀.2]) (by positivity))
      filter_upwards [Ioo_mem_nhdsGT hhmax_pos] with h ⟨hh_pos, hh_lt⟩
      have hu0_gt : u₁_star < u₀ := by
        have := lt_of_lt_of_le hh_lt (min_le_left _ _); linarith
      have hu0h_lt : u₀ + h < u₂_star := by
        have := lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (min_le_left _ _)); linarith
      have h4h_lt : 4 * h < δ_m / 2 := by
        have := lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (min_le_right _ _)); linarith
      have ht_seq : Tendsto
          (fun k : ℕ => ∑ i : Fin 3, ξ i * (γ_seq (φ k) (u₀ + h) i - γ_seq (φ k) u₀ i))
          atTop (nhds (∑ i : Fin 3, ξ i * (γ_star (u₀ + h) i - γ_star u₀ i))) := by
        have hu₀_ab : u₀ ∈ Icc a_lo b_hi := ⟨le_trans hu1_lo hu₀.1.le, le_trans hu₀.2.le hu2_hi⟩
        have hu₀h_ab : u₀ + h ∈ Icc a_lo b_hi :=
          ⟨le_trans hu1_lo (by linarith [hu₀.1, hh_pos]), le_trans hu0h_lt.le hu2_hi⟩
        refine tendsto_finsetSum Finset.univ fun i _ => tendsto_const_nhds.mul ?_
        have hp := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous
        exact ((hp.tendsto _).comp (hγ_star_tend (u₀ + h) hu₀h_ab)).sub
          ((hp.tendsto _).comp (hγ_star_tend u₀ hu₀_ab))
      have hlim_le : ∑ i : Fin 3, ξ i * (γ_star (u₀ + h) i - γ_star u₀ i) ≤
          (1 + ε) * Real.sqrt Q₀ * h := by
        refine le_of_tendsto ht_seq ?_
        have hev_u1 : ∀ᶠ k : ℕ in atTop, u₁_seq (φ k) < u₀ :=
          hu1_tend.eventually (gt_mem_nhds hu0_gt)
        have hev_u2 : ∀ᶠ k : ℕ in atTop, u₀ + h < u₂_seq (φ k) :=
          hu2_tend.eventually (lt_mem_nhds hu0h_lt)
        have hev_η : ∀ᶠ k : ℕ in atTop, η_seq (φ k) < ε / 2 :=
          ((hη_tend.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε)))
        have hev_unif := hunif_tend (δ_m / 4) (by positivity)
        filter_upwards [hev_u1, hev_u2, hev_η, hev_unif] with k hku1 hku2 hkη hkunif
        have hIcc_sub_k : Icc u₀ (u₀ + h) ⊆ Icc (u₁_seq (φ k)) (u₂_seq (φ k)) :=
          fun u hu => ⟨le_trans hku1.le hu.1, le_trans hu.2 hku2.le⟩
        have hIcc_ab : Icc u₀ (u₀ + h) ⊆ Icc a_lo b_hi :=
          fun u hu => ⟨le_trans (hu_range (φ k)).1 (hIcc_sub_k hu).1,
            le_trans (hIcc_sub_k hu).2 (hu_range (φ k)).2.2⟩
        have hlip_k_sub : LipschitzOnWith 3 (γ_seq (φ k)) (Icc u₀ (u₀ + h)) :=
          (hlip (φ k)).mono hIcc_ab
        obtain ⟨hdiff_k, hftc_k⟩ := lipschitzOnWith_vec3_ftc (by linarith [hh_pos]) hlip_k_sub
        have hsum_int_k : ∑ i : Fin 3, ξ i * (γ_seq (φ k) (u₀ + h) i - γ_seq (φ k) u₀ i) =
            ∫ u in u₀..(u₀ + h),
              ∑ i : Fin 3, ξ i * deriv (fun r => γ_seq (φ k) r i) u := by
          have hi : ∀ i : Fin 3,
              ξ i * (γ_seq (φ k) (u₀ + h) i - γ_seq (φ k) u₀ i) =
                ∫ u in u₀..(u₀ + h), ξ i * deriv (fun r => γ_seq (φ k) r i) u := by
            intro i; rw [← (hftc_k i).2, ← intervalIntegral.integral_const_mul]
          simp_rw [hi]
          exact (intervalIntegral.integral_finsetSum fun i _ =>
            (hftc_k i).1.const_mul (ξ i)).symm
        rw [hsum_int_k]
        have hint_lhs : IntervalIntegrable
            (fun u => ∑ i : Fin 3, ξ i * deriv (fun r => γ_seq (φ k) r i) u) volume u₀ (u₀ + h) :=
          IntervalIntegrable.sum Finset.univ fun i _ => (hftc_k i).1.const_mul (ξ i)
        have hint_rhs : IntervalIntegrable
            (fun _ : ℝ => (1 + ε) * Real.sqrt Q₀) volume u₀ (u₀ + h) :=
          intervalIntegrable_const
        have hrhs_val : (∫ _ in u₀..(u₀ + h), (1 + ε) * Real.sqrt Q₀) =
            (1 + ε) * Real.sqrt Q₀ * h := by
          simp [intervalIntegral.integral_const]; ring
        rw [← hrhs_val, intervalIntegral.integral_of_le (by linarith [hh_pos]),
          intervalIntegral.integral_of_le (by linarith [hh_pos])]
        refine integral_mono_ae hint_lhs.1 hint_rhs.1 ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
        have hne_end : ∀ᵐ u : ℝ ∂volume, u ≠ u₀ + h := by simp [ae_iff, measure_singleton]
        filter_upwards [hdiff_k, hspeed (φ k), hne_end] with u hdu hsp_k hne hu_ioc
        have hu_ioo : u ∈ Ioo u₀ (u₀ + h) := ⟨hu_ioc.1, lt_of_le_of_ne hu_ioc.2 hne⟩
        have hu_ioo_k : u ∈ Ioo (u₁_seq (φ k)) (u₂_seq (φ k)) :=
          ⟨lt_trans hku1 hu_ioo.1, lt_trans hu_ioo.2 hku2⟩
        let v_sp : Fin 3 → ℝ := fun i => deriv (fun r => γ_seq (φ k) r i) u
        have hv_abs : ∀ i : Fin 3, |v_sp i| ≤ 3 := fun i => by
          simpa using (hdu hu_ioo).2 i |>.2
        let zu : SpacetimePt4 := mkSpacetimePt4 u (γ_seq (φ k) u)
        have hzu_K : zu ∈ K := hmaps_K (φ k) u (Ioo_subset_Icc_self hu_ioo_k)
        have hdist_zu : ‖zu - z₀‖ < δ_m := by
          have hu_ab : u ∈ Icc a_lo b_hi := hIcc_ab (Ioo_subset_Icc_self hu_ioo)
          have hu0_ab : u₀ ∈ Icc a_lo b_hi := hIcc_ab ⟨le_rfl, by linarith [hh_pos]⟩
          have hsp_d : ‖γ_seq (φ k) u - γ_star u₀‖ ≤ 3 * h + δ_m / 4 := by
            have h1 : ‖γ_seq (φ k) u - γ_seq (φ k) u₀‖ ≤ 3 * h := by
              calc ‖γ_seq (φ k) u - γ_seq (φ k) u₀‖
                  ≤ (3 : NNReal) * dist u u₀ := (hlip (φ k)).norm_sub_le hu_ab hu0_ab
                _ = 3 * |u - u₀| := by rw [Real.dist_eq]; norm_cast
                _ ≤ 3 * h := by rw [abs_of_pos (sub_pos.mpr hu_ioo.1)]; linarith [hu_ioo.2]
            have h2 := (hkunif u₀ hu0_ab).le
            have htri := norm_add_le (γ_seq (φ k) u - γ_seq (φ k) u₀) (γ_seq (φ k) u₀ - γ_star u₀)
            have heq : (γ_seq (φ k) u - γ_seq (φ k) u₀) + (γ_seq (φ k) u₀ - γ_star u₀) =
                γ_seq (φ k) u - γ_star u₀ := by abel
            rw [heq] at htri; linarith
          have hzu_sub := hmk_norm_sub u u₀ (γ_seq (φ k) u) (γ_star u₀)
          have hu_le_h : |u - u₀| ≤ h := by
            rw [abs_of_pos (sub_pos.mpr hu_ioo.1)]; linarith [hu_ioo.2]
          linarith
        have hH_diff_u := hH_diff_all zu hzu_K hdist_zu
        have hH0_le : dotProduct v_sp (H₀.mulVec v_sp) ≤ (1 + ε) ^ 2 := by
          have hdiff_q : dotProduct v_sp (H₀.mulVec v_sp) -
              dotProduct v_sp ((admSpatialBlock4 g zu).mulVec v_sp) ≤ 243 * η_m := by
            have hdq : dotProduct v_sp (H₀.mulVec v_sp) -
                dotProduct v_sp ((admSpatialBlock4 g zu).mulVec v_sp) =
                ∑ i : Fin 3, ∑ j : Fin 3,
                  (v_sp i * v_sp j) * (H₀ i j - admSpatialBlock4 g zu i j) := by
              dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_three]; ring
            rw [hdq]
            calc ∑ i : Fin 3, ∑ j : Fin 3,
                    (v_sp i * v_sp j) * (H₀ i j - admSpatialBlock4 g zu i j)
                ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 27 * η_m := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                  have hij : |v_sp i * v_sp j| ≤ 27 := by
                    rw [abs_mul]
                    have := mul_le_mul (hv_abs i) (hv_abs j) (abs_nonneg _) (by norm_num)
                    linarith
                  have h1 := le_abs_self ((v_sp i * v_sp j) * (H₀ i j - admSpatialBlock4 g zu i j))
                  rw [abs_mul, abs_sub_comm] at h1
                  exact le_trans h1 (mul_le_mul hij (hH_diff_u i j).le (abs_nonneg _) (by norm_num))
              _ = 243 * η_m := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          have hsp_u := hsp_k hu_ioo_k
          have h243 : 243 * η_m = ε / 2 := by dsimp only [η_m]; ring
          nlinarith [sq_nonneg ε]
        have hcs_H0 : (∑ i : Fin 3, ξ i * v_sp i) ^ 2 ≤ Q₀ * dotProduct v_sp (H₀.mulVec v_sp) := by
          let P_val := ∑ i : Fin 3, ξ i * v_sp i
          let u_vec : Fin 3 → ℝ := fun i => P_val * w i - Q₀ * v_sp i
          let u_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm u_vec
          have hu_nn : 0 ≤ dotProduct u_vec (H₀.mulVec u_vec) := by
            obtain ⟨_, hwb0, _⟩ := sync_near_mink_spatial_bounds (hsync z₀ hz₀_K) (hnear z₀ hz₀_K)
            exact le_trans (by positivity) (hwb0 u_euc).1
          have hexp : dotProduct u_vec (H₀.mulVec u_vec) =
              Q₀ * (Q₀ * dotProduct v_sp (H₀.mulVec v_sp) - P_val ^ 2) := by
            have hsym01 : H₀ 1 0 = H₀ 0 1 := hH₀_sym.apply 0 1
            have hsym02 : H₀ 2 0 = H₀ 0 2 := hH₀_sym.apply 0 2
            have hsym12 : H₀ 2 1 = H₀ 1 2 := hH₀_sym.apply 1 2
            dsimp only [u_vec, Q₀, P_val, ξ, dotProduct, Matrix.mulVec]
            simp only [Fin.sum_univ_three, hsym01, hsym02, hsym12]
            ring
          rw [hexp] at hu_nn
          nlinarith [hQ_pos, hu_nn]
        have hsq_final : (∑ i : Fin 3, ξ i * v_sp i) ^ 2 ≤ ((1 + ε) * Real.sqrt Q₀) ^ 2 := by
          calc (∑ i : Fin 3, ξ i * v_sp i) ^ 2
              ≤ Q₀ * (1 + ε) ^ 2 := le_trans hcs_H0 (mul_le_mul_of_nonneg_left hH0_le hQ_pos.le)
            _ = ((1 + ε) * Real.sqrt Q₀) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hQ_pos.le]; ring
        have hrhs_nn : 0 ≤ (1 + ε) * Real.sqrt Q₀ := by
          have := Real.sqrt_nonneg Q₀; positivity
        exact (abs_le_of_sq_le_sq' hsq_final hrhs_nn).2
      have hm := mul_le_mul_of_nonneg_left hlim_le (inv_pos.mpr hh_pos).le
      have hcancel : h⁻¹ * ((1 + ε) * Real.sqrt Q₀ * h) = (1 + ε) * Real.sqrt Q₀ := by
        field_simp [hh_pos.ne']
      rwa [hcancel] at hm
  -- Step 6: Upgrade `γ_star` from `3`-Lipschitz to `2`-Lipschitz on `Icc u₁_star u₂_star`.
  have hγ_lip2 : LipschitzOnWith 2 γ_star (Icc u₁_star u₂_star) := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_
    rw [dist_eq_norm]
    have hnorm_sub : ∀ s₁ s₂ : ℝ, u₁_star ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u₂_star →
        ‖γ_star s₂ - γ_star s₁‖ ≤ 2 * (s₂ - s₁) := by
      intro s₁ s₂ hs1 hs12 hs2
      let Δx : Vec3 := γ_star s₂ - γ_star s₁
      by_cases hΔ0 : Δx = 0
      · change ‖Δx‖ ≤ _; rw [hΔ0, norm_zero]; linarith
      · have hnorm_pos : 0 < ‖Δx‖ := norm_pos_iff.mpr hΔ0
        let ζ : Fin 3 → ℝ := fun i => Δx i / ‖Δx‖
        have hζ_sq : ∑ i : Fin 3, (ζ i) ^ 2 = 1 := by
          have h1 : ‖Δx‖ ^ 2 = ∑ i : Fin 3, (Δx i) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
          dsimp only [ζ]
          simp_rw [div_pow, ← Finset.sum_div, ← h1]
          exact div_self (pow_ne_zero 2 hnorm_pos.ne')
        have hlip_s : LipschitzOnWith 3 γ_star (Icc s₁ s₂) :=
          hγ_lip3_sub.mono fun u hu => ⟨le_trans hs1 hu.1, le_trans hu.2 hs2⟩
        obtain ⟨_, hftc_s⟩ := lipschitzOnWith_vec3_ftc hs12 hlip_s
        have hlhs : ‖Δx‖ = ∫ u in s₁..s₂, ∑ i : Fin 3, ζ i * deriv (fun r => γ_star r i) u := by
          have h1 : ‖Δx‖ = ∑ i : Fin 3, ζ i * (γ_star s₂ i - γ_star s₁ i) := by
            have hsq : ‖Δx‖ ^ 2 = ∑ i : Fin 3, (Δx i) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
            change ‖Δx‖ = ∑ i : Fin 3, (Δx i / ‖Δx‖) * Δx i
            have h2 : (∑ i : Fin 3, (Δx i / ‖Δx‖) * Δx i) = (∑ i : Fin 3, (Δx i) ^ 2) / ‖Δx‖ := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [h2, ← hsq, sq, mul_div_cancel_right₀ _ hnorm_pos.ne']
          rw [h1]
          have hi : ∀ i : Fin 3,
              ζ i * (γ_star s₂ i - γ_star s₁ i) =
                ∫ u in s₁..s₂, ζ i * deriv (fun r => γ_star r i) u := by
            intro i; rw [← (hftc_s i).2, ← intervalIntegral.integral_const_mul]
          simp_rw [hi]
          exact (intervalIntegral.integral_finsetSum fun i _ =>
            (hftc_s i).1.const_mul (ζ i)).symm
        rw [hlhs]
        have hrhs : (2 : ℝ) * (s₂ - s₁) = ∫ _ in s₁..s₂, (2 : ℝ) := by
          simp [intervalIntegral.integral_const]; ring
        rw [hrhs, intervalIntegral.integral_of_le hs12, intervalIntegral.integral_of_le hs12]
        have hint_l : IntervalIntegrable
            (fun u => ∑ i : Fin 3, ζ i * deriv (fun r => γ_star r i) u) volume s₁ s₂ :=
          IntervalIntegrable.sum Finset.univ fun i _ => (hftc_s i).1.const_mul (ζ i)
        refine integral_mono_ae hint_l.1 intervalIntegrable_const.1
          ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
        have hne_s2 : ∀ᵐ u : ℝ ∂volume, u ≠ s₂ := by simp [ae_iff, measure_singleton]
        filter_upwards [hspeed_star, hne_s2] with u hsp hne hu_ioc
        have hu_ioo : u ∈ Ioo u₁_star u₂_star :=
          ⟨lt_of_le_of_lt hs1 hu_ioc.1, lt_of_lt_of_le (lt_of_le_of_ne hu_ioc.2 hne) hs2⟩
        let v_u : Fin 3 → ℝ := fun i => deriv (fun r => γ_star r i) u
        let v_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm v_u
        have hzu_K : mkSpacetimePt4 u (γ_star u) ∈ K := hγ_maps_K u (Ioo_subset_Icc_self hu_ioo)
        obtain ⟨_, hwb_u, _⟩ := sync_near_mink_spatial_bounds (hsync _ hzu_K) (hnear _ hzu_K)
        have hv_sq : ∑ i : Fin 3, (v_u i) ^ 2 ≤ 100 / 99 := by
          have h1 := le_trans (hwb_u v_euc).1 (hsp hu_ioo)
          have h2 : ‖v_euc‖ ^ 2 = ∑ i : Fin 3, (v_u i) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
          rw [h2] at h1; linarith
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ζ v_u
        rw [hζ_sq, one_mul] at hcs
        have h4 : (∑ i : Fin 3, ζ i * v_u i) ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith
        exact (abs_le_of_sq_le_sq' h4 (by norm_num)).2
    rcases le_total r₁ r₂ with hle | hge
    · rw [norm_sub_rev]
      calc ‖γ_star r₂ - γ_star r₁‖ ≤ 2 * (r₂ - r₁) := hnorm_sub r₁ r₂ hr₁.1 hle hr₂.2
        _ = (2 : NNReal) * dist r₁ r₂ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; norm_cast
    · calc ‖γ_star r₁ - γ_star r₂‖ ≤ 2 * (r₁ - r₂) := hnorm_sub r₂ r₁ hr₂.1 hge hr₁.2
        _ = (2 : NNReal) * dist r₁ r₂ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; norm_cast
  exact ⟨φ, u₁_star, u₂_star, γ_star, hφ_mono, hu1_lo, hu12_star, hu2_hi,
    hu1_tend, hu2_tend, hγ_lip3, hunif_tend, {
      le_u := hu12_star
      maps_to := hγ_maps_K
      lipschitz := hγ_lip2
      ae_spatial_speed := hspeed_star
    }⟩

/-- Sharper `(11 / 10)`-Lipschitz bound for any `IsSyncTimeCausalCurve4 g Ω u₁ u₂ γ` when `g` is
synchronous and within `1 / 100` of `etaMat4` on `Ω`. -/
lemma syncTimeCausalCurve4_norm_sub_le_eleven_tenths {g : Sym2Field4} {Ω : Set SpacetimePt4}
    (hsync : ∀ z ∈ Ω, g z 0 0 = -1 ∧
      ∀ i : Fin 3, g z 0 (spatialIdx4 i) = 0 ∧ g z (spatialIdx4 i) 0 = 0)
    (hnear : ∀ z ∈ Ω, matL1Norm4 (g z - etaMat4) ≤ 1 / 100)
    {u₁ u₂ : ℝ} {γ : ℝ → Vec3} (hγ : IsSyncTimeCausalCurve4 g Ω u₁ u₂ γ)
    {s₁ s₂ : ℝ} (hs₁ : u₁ ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ u₂) :
    ‖γ s₂ - γ s₁‖ ≤ (11 / 10 : ℝ) * (s₂ - s₁) := by
  let Δx : Vec3 := γ s₂ - γ s₁
  by_cases hΔ0 : Δx = 0
  · change ‖Δx‖ ≤ _; rw [hΔ0, norm_zero]; positivity
  · have hnorm_pos : 0 < ‖Δx‖ := norm_pos_iff.mpr hΔ0
    let ζ : Fin 3 → ℝ := fun i => Δx i / ‖Δx‖
    have hζ_sq : ∑ i : Fin 3, (ζ i) ^ 2 = 1 := by
      have h1 : ‖Δx‖ ^ 2 = ∑ i : Fin 3, (Δx i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      dsimp only [ζ]
      simp_rw [div_pow, ← Finset.sum_div, ← h1]
      exact div_self (pow_ne_zero 2 hnorm_pos.ne')
    have hlip_s : LipschitzOnWith 2 γ (Icc s₁ s₂) :=
      hγ.lipschitz.mono fun u hu => ⟨le_trans hs₁ hu.1, le_trans hu.2 hs₂⟩
    obtain ⟨_, hftc_s⟩ := lipschitzOnWith_vec3_ftc hs₁₂ hlip_s
    have hlhs : ‖Δx‖ = ∫ u in s₁..s₂, ∑ i : Fin 3, ζ i * deriv (fun r => γ r i) u := by
      have h1 : ‖Δx‖ = ∑ i : Fin 3, ζ i * (γ s₂ i - γ s₁ i) := by
        have hsq : ‖Δx‖ ^ 2 = ∑ i : Fin 3, (Δx i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        change ‖Δx‖ = ∑ i : Fin 3, (Δx i / ‖Δx‖) * Δx i
        have h2 : (∑ i : Fin 3, (Δx i / ‖Δx‖) * Δx i) = (∑ i : Fin 3, (Δx i) ^ 2) / ‖Δx‖ := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2, ← hsq, sq, mul_div_cancel_right₀ _ hnorm_pos.ne']
      rw [h1]
      have hi : ∀ i : Fin 3,
          ζ i * (γ s₂ i - γ s₁ i) = ∫ u in s₁..s₂, ζ i * deriv (fun r => γ r i) u := by
        intro i; rw [← (hftc_s i).2, ← intervalIntegral.integral_const_mul]
      simp_rw [hi]
      exact (intervalIntegral.integral_finsetSum fun i _ => (hftc_s i).1.const_mul (ζ i)).symm
    rw [hlhs]
    have hrhs : (11 / 10 : ℝ) * (s₂ - s₁) = ∫ _ in s₁..s₂, (11 / 10 : ℝ) := by
      simp [intervalIntegral.integral_const]; ring
    rw [hrhs, intervalIntegral.integral_of_le hs₁₂, intervalIntegral.integral_of_le hs₁₂]
    have hint_l : IntervalIntegrable
        (fun u => ∑ i : Fin 3, ζ i * deriv (fun r => γ r i) u) volume s₁ s₂ :=
      IntervalIntegrable.sum Finset.univ fun i _ => (hftc_s i).1.const_mul (ζ i)
    refine integral_mono_ae hint_l.1 intervalIntegrable_const.1
      ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
    have hne_s2 : ∀ᵐ u : ℝ ∂volume, u ≠ s₂ := by simp [ae_iff, measure_singleton]
    filter_upwards [hγ.ae_spatial_speed, hne_s2] with u hsp hne hu_ioc
    have hu_ioo : u ∈ Ioo u₁ u₂ :=
      ⟨lt_of_le_of_lt hs₁ hu_ioc.1, lt_of_lt_of_le (lt_of_le_of_ne hu_ioc.2 hne) hs₂⟩
    let v_u : Fin 3 → ℝ := fun i => deriv (fun r => γ r i) u
    let v_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm v_u
    have hzu_Ω : mkSpacetimePt4 u (γ u) ∈ Ω := hγ.maps_to u (Ioo_subset_Icc_self hu_ioo)
    obtain ⟨_, hwb_u, _⟩ := sync_near_mink_spatial_bounds (hsync _ hzu_Ω) (hnear _ hzu_Ω)
    have hv_sq : ∑ i : Fin 3, (v_u i) ^ 2 ≤ 100 / 99 := by
      have h1 := le_trans (hwb_u v_euc).1 (hsp hu_ioo)
      have h2 : ‖v_euc‖ ^ 2 = ∑ i : Fin 3, (v_u i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
      rw [h2] at h1; linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ζ v_u
    rw [hζ_sq, one_mul] at hcs
    have hbd : (∑ i : Fin 3, ζ i * v_u i) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hbd (by norm_num)).2

/-- Concatenation of two `IsSyncTimeCausalCurve4 g Ω` curves at a common coordinate time `u₂`. -/
lemma IsSyncTimeCausalCurve4.trans {g : Sym2Field4} {Ω : Set SpacetimePt4}
    {u₁ u₂ u₃ : ℝ} {γ₁ γ₂ : ℝ → Vec3}
    (h₁ : IsSyncTimeCausalCurve4 g Ω u₁ u₂ γ₁)
    (h₂ : IsSyncTimeCausalCurve4 g Ω u₂ u₃ γ₂)
    (hjoin : γ₁ u₂ = γ₂ u₂) :
    let γ : ℝ → Vec3 := fun u => if u ≤ u₂ then γ₁ u else γ₂ u
    IsSyncTimeCausalCurve4 g Ω u₁ u₃ γ ∧
    (∀ u ∈ Icc u₁ u₂, γ u = γ₁ u) ∧
    (∀ u ∈ Icc u₂ u₃, γ u = γ₂ u) := by
  intro γ
  have h1_eq : ∀ u ∈ Icc u₁ u₂, γ u = γ₁ u := fun u hu => by
    dsimp only [γ]; split_ifs with hle
    · rfl
    · exact False.elim (hle hu.2)
  have h2_eq : ∀ u ∈ Icc u₂ u₃, γ u = γ₂ u := fun u hu => by
    dsimp only [γ]
    split_ifs with hle
    · have heq : u = u₂ := le_antisymm hle hu.1
      rw [heq, hjoin]
    · rfl
  have hu13 : u₁ ≤ u₃ := le_trans h₁.le_u h₂.le_u
  have hmaps : ∀ u ∈ Icc u₁ u₃, mkSpacetimePt4 u (γ u) ∈ Ω := by
    intro u hu
    by_cases hle : u ≤ u₂
    · rw [h1_eq u ⟨hu.1, hle⟩]; exact h₁.maps_to u ⟨hu.1, hle⟩
    · have hge : u₂ ≤ u := le_of_not_ge hle
      rw [h2_eq u ⟨hge, hu.2⟩]; exact h₂.maps_to u ⟨hge, hu.2⟩
  have hdist_ord : ∀ s₁ s₂ : ℝ, u₁ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u₃ →
      dist (γ s₁) (γ s₂) ≤ (2 : NNReal) * dist s₁ s₂ := by
    intro s₁ s₂ hs1 hs12 hs2
    by_cases hs2_le : s₂ ≤ u₂
    · rw [h1_eq s₁ ⟨hs1, le_trans hs12 hs2_le⟩, h1_eq s₂ ⟨le_trans hs1 hs12, hs2_le⟩]
      exact h₁.lipschitz.dist_le_mul s₁ ⟨hs1, le_trans hs12 hs2_le⟩ s₂ ⟨le_trans hs1 hs12, hs2_le⟩
    · by_cases hs1_ge : u₂ ≤ s₁
      · rw [h2_eq s₁ ⟨hs1_ge, le_trans hs12 hs2⟩, h2_eq s₂ ⟨le_trans hs1_ge hs12, hs2⟩]
        exact h₂.lipschitz.dist_le_mul s₁ ⟨hs1_ge, le_trans hs12 hs2⟩ s₂ ⟨le_trans hs1_ge hs12, hs2⟩
      · have hs1_le : s₁ ≤ u₂ := le_of_not_ge hs1_ge
        have hs2_ge : u₂ ≤ s₂ := le_of_not_ge hs2_le
        have hd1 : dist (γ s₁) (γ u₂) ≤ (2 : NNReal) * dist s₁ u₂ := by
          rw [h1_eq s₁ ⟨hs1, hs1_le⟩, h1_eq u₂ ⟨h₁.le_u, le_rfl⟩]
          exact h₁.lipschitz.dist_le_mul s₁ ⟨hs1, hs1_le⟩ u₂ ⟨h₁.le_u, le_rfl⟩
        have hd2 : dist (γ u₂) (γ s₂) ≤ (2 : NNReal) * dist u₂ s₂ := by
          rw [h2_eq u₂ ⟨le_rfl, h₂.le_u⟩, h2_eq s₂ ⟨hs2_ge, hs2⟩]
          exact h₂.lipschitz.dist_le_mul u₂ ⟨le_rfl, h₂.le_u⟩ s₂ ⟨hs2_ge, hs2⟩
        have hd_add : dist s₁ u₂ + dist u₂ s₂ = dist s₁ s₂ := by
          simp only [Real.dist_eq]
          rw [abs_sub_comm s₁ u₂, abs_of_nonneg (sub_nonneg.mpr hs1_le),
            abs_sub_comm u₂ s₂, abs_of_nonneg (sub_nonneg.mpr hs2_ge),
            abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hs12)]
          ring
        calc dist (γ s₁) (γ s₂) ≤ dist (γ s₁) (γ u₂) + dist (γ u₂) (γ s₂) := dist_triangle _ _ _
          _ ≤ (2 : NNReal) * dist s₁ u₂ + (2 : NNReal) * dist u₂ s₂ := add_le_add hd1 hd2
          _ = (2 : NNReal) * dist s₁ s₂ := by rw [← mul_add, hd_add]
  have hlip : LipschitzOnWith 2 γ (Icc u₁ u₃) := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_
    rcases le_total r₁ r₂ with hle | hge
    · exact hdist_ord r₁ r₂ hr₁.1 hle hr₂.2
    · rw [dist_comm, dist_comm r₁ r₂]
      exact hdist_ord r₂ r₁ hr₂.1 hge hr₁.2
  have hne_u2 : ∀ᵐ u : ℝ ∂volume, u ≠ u₂ := by simp [ae_iff, measure_singleton]
  have hspeed : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁ u₃ →
      let w : Fin 3 → ℝ := fun i => deriv (fun r => γ r i) u
      dotProduct w ((admSpatialBlock4 g (mkSpacetimePt4 u (γ u))).mulVec w) ≤ 1 := by
    filter_upwards [h₁.ae_spatial_speed, h₂.ae_spatial_speed, hne_u2] with u hs1 hs2 hne hu
    rcases lt_trichotomy u u₂ with hlt | heq | hgt
    · have hu1 : u ∈ Ioo u₁ u₂ := ⟨hu.1, hlt⟩
      have hev : ∀ i : Fin 3, (fun r => γ r i) =ᶠ[nhds u] (fun r => γ₁ r i) := by
        intro i
        filter_upwards [Ioo_mem_nhds hu.1 hlt] with r hr
        rw [h1_eq r (Ioo_subset_Icc_self hr)]
      have hw : (fun i : Fin 3 => deriv (fun r => γ r i) u) =
          fun i : Fin 3 => deriv (fun r => γ₁ r i) u := funext fun i => (hev i).deriv_eq
      rw [h1_eq u (Ioo_subset_Icc_self hu1)]
      simpa only [hw] using hs1 hu1
    · exact False.elim (hne heq)
    · have hu2 : u ∈ Ioo u₂ u₃ := ⟨hgt, hu.2⟩
      have hev : ∀ i : Fin 3, (fun r => γ r i) =ᶠ[nhds u] (fun r => γ₂ r i) := by
        intro i
        filter_upwards [Ioo_mem_nhds hgt hu.2] with r hr
        rw [h2_eq r (Ioo_subset_Icc_self hr)]
      have hw : (fun i : Fin 3 => deriv (fun r => γ r i) u) =
          fun i : Fin 3 => deriv (fun r => γ₂ r i) u := funext fun i => (hev i).deriv_eq
      rw [h2_eq u (Ioo_subset_Icc_self hu2)]
      simpa only [hw] using hs2 hu2
  exact ⟨⟨hu13, hmaps, hlip, hspeed⟩, h1_eq, h2_eq⟩

/-- **Sharp `(6 / 5)`-Linear Growth of `D.L_trans` (`L_trans_abs_le_six_fifths_norm`)**:
Since `D.L_trans 0 = 0`, `D.L_trans` is spacelike for `D.g_bar` off `0` (`D.hL_off_tip_spacelike`),
and `D.g_bar` is within `1 / 100` of `minkowskiMetric4`, we have
`|D.L_trans x| ≤ (6 / 5) * ‖x‖` for every `x ∈ Metric.ball (0 : Vec3) D.r_x`. -/
lemma L_trans_abs_le_six_fifths_norm {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) :
    ∀ x ∈ Metric.ball (0 : Vec3) D.r_x, |D.L_trans x| ≤ (6 / 5 : ℝ) * ‖x‖ := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0, D.hL_trans_zero, norm_zero, abs_zero, mul_zero]
  · have hxn_lt : ‖x‖ < D.r_x := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let f : ℝ → ℝ := fun t => D.L_trans (t • x)
    have hf_lip : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        |f t₂ - f t₁| ≤ (4 * Λ * ‖x‖) * |t₂ - t₁| := by
      intro t₁ ht₁ t₂ ht₂
      have h1_cl : t₁ • x ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₁.1]
        nlinarith [ht₁.2, hxn_lt, D.hrx_pos]
      have h2_cl : t₂ • x ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₂.1]
        nlinarith [ht₂.2, hxn_lt, D.hrx_pos]
      have hlip := D.hL_trans_lip (t₂ • x) h2_cl (t₁ • x) h1_cl
      rw [← sub_smul, norm_smul, Real.norm_eq_abs] at hlip
      calc |f t₂ - f t₁| ≤ 4 * Λ * (|t₂ - t₁| * ‖x‖) := hlip
        _ = (4 * Λ * ‖x‖) * |t₂ - t₁| := by ring
    have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt f ((fderiv ℝ D.L_trans (t • x)) x) t ∧
        |(fderiv ℝ D.L_trans (t • x)) x| ≤ (6 / 5 : ℝ) * ‖x‖ := by
      intro t ht
      have htx_mem : t • x ∈ Metric.ball (0 : Vec3) D.r_x \ {0} := by
        refine ⟨?_, fun h0 => hx0 ((smul_eq_zero.mp h0).resolve_left ht.1.ne')⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
        nlinarith [ht.2, hxn_lt]
      have hopen : IsOpen (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hdiff_L : DifferentiableAt ℝ D.L_trans (t • x) :=
        (D.hL_off_tip_cd.contDiffAt (hopen.mem_nhds htx_mem)).differentiableAt (by simp)
      have hline : HasDerivAt (fun r : ℝ => r • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      have hd_f : HasDerivAt f ((fderiv ℝ D.L_trans (t • x)) x) t :=
        hdiff_L.hasFDerivAt.comp_hasDerivAt t hline
      have hsp := D.hL_off_tip_spacelike (t • x) htx_mem x hx0
      let z_t := mkSpacetimePt4 (D.L_trans (t • x)) (t • x)
      have hnear_z : matL1Norm4 (D.g_bar z_t - etaMat4) ≤ 1 / 100 := by
        have h1 := D.hg_bar_near_mink z_t
        have hmink : minkowskiMetric4 z_t = etaMat4 := by
          ext μ ν; fin_cases μ <;> fin_cases ν <;> rfl
        rwa [← hmink]
      obtain ⟨_, hwb_z, _⟩ := sync_near_mink_spatial_bounds (D.hg_bar_sync z_t) hnear_z
      have hsq : ((fderiv ℝ D.L_trans (t • x)) x) ^ 2 ≤ ((6 / 5 : ℝ) * ‖x‖) ^ 2 := by
        calc ((fderiv ℝ D.L_trans (t • x)) x) ^ 2
            ≤ (101 / 100 : ℝ) * ‖x‖ ^ 2 := le_trans hsp.le (hwb_z x).2
          _ ≤ ((6 / 5 : ℝ) * ‖x‖) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      exact ⟨hd_f, (abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity)))⟩
    -- Apply MVT on `[δ, 1 - δ]` for all `δ ∈ (0, 1/4)` and pass `δ → 0⁺` using `hf_lip`:
    suffices hfor_δ : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4),
        |D.L_trans x| ≤ (6 / 5 : ℝ) * ‖x‖ + 2 * (4 * Λ * ‖x‖) * δ by
      by_contra hnot
      have hgt : (6 / 5 : ℝ) * ‖x‖ < |D.L_trans x| := lt_of_not_ge hnot
      let δ₀ := min (1 / 8 : ℝ) ((|D.L_trans x| - (6 / 5 : ℝ) * ‖x‖) / (4 * (4 * Λ * ‖x‖)))
      have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hδ₀_lt : δ₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h1 := hfor_δ δ₀ ⟨hδ₀_pos, hδ₀_lt⟩
      have h2 : δ₀ ≤ (|D.L_trans x| - (6 / 5 : ℝ) * ‖x‖) / (4 * (4 * Λ * ‖x‖)) := min_le_right _ _
      have h3 : 2 * (4 * Λ * ‖x‖) * δ₀ ≤ (|D.L_trans x| - (6 / 5 : ℝ) * ‖x‖) / 2 := by
        have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (4 * Λ * ‖x‖) by positivity)
        have hne : (4 * Λ * ‖x‖) ≠ 0 := by positivity
        have heq : 2 * (4 * Λ * ‖x‖) *
            ((|D.L_trans x| - (6 / 5 : ℝ) * ‖x‖) / (4 * (4 * Λ * ‖x‖))) =
            (|D.L_trans x| - (6 / 5 : ℝ) * ‖x‖) / 2 := by field_simp [hne]; ring
        rwa [heq] at hm
      linarith
    intro δ hδ
    have hIcc_ioo : Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 :=
      fun t ht => ⟨lt_of_lt_of_le hδ.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hδ.1])⟩
    have hmvt := (convex_Icc δ (1 - δ)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hf_deriv t (hIcc_ioo ht)).1.differentiableAt)
      (fun t ht => by
        rw [(hf_deriv t (hIcc_ioo ht)).1.deriv, Real.norm_eq_abs]
        exact (hf_deriv t (hIcc_ioo ht)).2)
      ⟨le_rfl, by linarith [hδ.2]⟩ ⟨by linarith [hδ.2], le_rfl⟩
    have habs_len : |(1 - δ) - δ| = 1 - 2 * δ := by
      rw [show (1 - δ) - δ = 1 - 2 * δ by ring, abs_of_nonneg (by linarith [hδ.2])]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, habs_len] at hmvt
    have hf0 : f 0 = 0 := by dsimp only [f]; rw [zero_smul, D.hL_trans_zero]
    have hf1 : f 1 = D.L_trans x := by dsimp only [f]; rw [one_smul]
    have he1 := hf_lip (1 - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ 1 ⟨zero_le_one, le_rfl⟩
    have he0 := hf_lip 0 ⟨le_rfl, zero_le_one⟩ δ ⟨hδ.1.le, by linarith [hδ.2]⟩
    have habs1 : |(1 : ℝ) - (1 - δ)| = δ := by rw [show (1 : ℝ) - (1 - δ) = δ by ring, abs_of_pos hδ.1]
    have habs0 : |δ - 0| = δ := by rw [sub_zero, abs_of_pos hδ.1]
    rw [habs1, hf1] at he1
    rw [habs0, hf0, sub_zero] at he0
    have htri1 := abs_sub_le (D.L_trans x) (f (1 - δ)) 0
    have htri2 := abs_sub_le (f (1 - δ)) (f δ) 0
    simp only [sub_zero] at htri1 htri2
    have hlen : 1 - 2 * δ ≤ 1 := by linarith [hδ.1]
    have hmvt' : |f (1 - δ) - f δ| ≤ (6 / 5 : ℝ) * ‖x‖ :=
      le_trans (by simpa [show 1 - δ - δ = 1 - 2 * δ by ring] using hmvt)
        (mul_le_of_le_one_right (by positivity) hlen)
    linarith

/-- **Almost-Everywhere Chain Rule for `D.L_trans ∘ γ` Across the Non-Smooth Tip `0`
(`ae_hasDerivAt_L_trans_comp_spatial`)**:
For any Lipschitz spatial curve `γ : ℝ → Vec3` on `[a, b]` mapping into `Metric.ball 0 D.r_x`,
for almost every `u ∈ (a, b)`, `γ` is differentiable at `u` (`HasDerivAt γ v u` where
`v i = deriv (fun r => γ r i) u`) AND:
- if `γ u ≠ 0`, `HasDerivAt (fun r => D.L_trans (γ r)) ((fderiv ℝ D.L_trans (γ u)) v) u`;
- if `γ u = 0`, `v = 0` and `HasDerivAt (fun r => D.L_trans (γ r)) 0 u`. -/
theorem ae_hasDerivAt_L_trans_comp_spatial {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    {a b : ℝ} (hab : a ≤ b) {C_lip : NNReal} {γ : ℝ → Vec3}
    (hlip : LipschitzOnWith C_lip γ (Icc a b))
    (hmaps : ∀ u ∈ Icc a b, γ u ∈ Metric.ball (0 : Vec3) D.r_x) :
    ∀ᵐ u : ℝ ∂volume, u ∈ Ioo a b →
      let v : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => deriv (fun r => γ r i) u)
      HasDerivAt γ v u ∧
      ((γ u ≠ 0 ∧ HasDerivAt (fun r => D.L_trans (γ r)) ((fderiv ℝ D.L_trans (γ u)) v) u) ∨
       (γ u = 0 ∧ v = 0 ∧ HasDerivAt (fun r => D.L_trans (γ r)) 0 u)) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  -- Step 1: Isolated points of `S_zero = {u ∈ Ioo a b | γ u = 0}` inject into `ℚ × ℚ`, hence countable.
  let S_zero : Set ℝ := {u : ℝ | u ∈ Ioo a b ∧ γ u = 0}
  let S_iso : Set ℝ := {u : ℝ | u ∈ S_zero ∧ ∃ δ > 0, Ioo (u - δ) (u + δ) ∩ S_zero = {u}}
  have hS_iso_cnt : S_iso.Countable := by
    have hex_Q : ∀ u : S_iso, ∃ pq : ℚ × ℚ,
        (pq.1 : ℝ) < (u : ℝ) ∧ (u : ℝ) < (pq.2 : ℝ) ∧
        ∀ w ∈ Ioo (pq.1 : ℝ) (pq.2 : ℝ), w ∈ S_zero → w = (u : ℝ) := by
      intro ⟨u, hu_S, δ, hδ, hiso⟩
      obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show u - δ < u by linarith)
      obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show u < u + δ by linarith)
      refine ⟨(q₁, q₂), hq₁_lt, hq₂_gt, fun w hw_ioo hw_S => ?_⟩
      have hw_inter : w ∈ Ioo (u - δ) (u + δ) ∩ S_zero :=
        ⟨⟨lt_trans hq₁_gt hw_ioo.1, lt_trans hw_ioo.2 hq₂_lt⟩, hw_S⟩
      rwa [hiso, Set.mem_singleton_iff] at hw_inter
    choose f_Q hf_Q using hex_Q
    have hinj : Function.Injective f_Q := by
      intro u₁ u₂ heq
      ext
      have hu2_in : (u₂ : ℝ) ∈ Ioo ((f_Q u₁).1 : ℝ) ((f_Q u₁).2 : ℝ) := by
        rw [heq]; exact ⟨(hf_Q u₂).1, (hf_Q u₂).2.1⟩
      exact ((hf_Q u₁).2.2 (u₂ : ℝ) hu2_in u₂.2.1).symm
    have : Countable S_iso := hinj.countable
    exact Set.countable_coe_iff.mp ‹_›
  have hno_iso_ae : ∀ᵐ u : ℝ ∂volume, u ∉ S_iso := by
    rw [ae_iff]
    have hsub : {u : ℝ | ¬ u ∉ S_iso} = S_iso := by ext u; simp
    rw [hsub]
    exact hS_iso_cnt.measure_zero volume
  -- Step 2: Combine with `lipschitzOnWith_vec3_ftc` a.e. differentiability of `γ`.
  obtain ⟨hγ_diff_ae, _⟩ := lipschitzOnWith_vec3_ftc hab hlip
  filter_upwards [hγ_diff_ae, hno_iso_ae] with u hdu hnot_iso hu_ioo
  obtain ⟨hd_vec, hd_coord⟩ := hdu hu_ioo
  let v : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => deriv (fun r => γ r i) u)
  have hv_eq : deriv γ u = v := by
    ext i
    have h1 := ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hd_vec.hasDerivAt).deriv
    exact h1.symm
  have hd_v : HasDerivAt γ v u := hv_eq ▸ hd_vec.hasDerivAt
  refine ⟨hd_v, ?_⟩
  by_cases hγ0 : γ u = 0
  · right
    have hu_Sz : u ∈ S_zero := ⟨hu_ioo, hγ0⟩
    have hex_seq : ∀ n : ℕ, ∃ t : ℝ,
        t ∈ Ioo (u - 1 / ((n : ℝ) + 1)) (u + 1 / ((n : ℝ) + 1)) ∧ t ∈ S_zero ∧ t ≠ u := by
      intro n
      by_contra hnone
      have hforall : ∀ t : ℝ,
          t ∈ Ioo (u - 1 / ((n : ℝ) + 1)) (u + 1 / ((n : ℝ) + 1)) → t ∈ S_zero → t = u := by
        intro t ht1 ht2
        by_contra hne
        exact hnone ⟨t, ht1, ht2, hne⟩
      apply hnot_iso
      refine ⟨hu_Sz, 1 / ((n : ℝ) + 1), by positivity, ?_⟩
      ext t; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨ht1, ht2⟩ => hforall t ht1 ht2, fun heq => ?_⟩
      subst heq
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨⟨by linarith, by linarith⟩, hu_Sz⟩
    choose t_seq ht_seq using hex_seq
    have ht_tend : Tendsto t_seq atTop (nhds u) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have h1 : 1 / ((n : ℝ) + 1) < ε := by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hn_pos]
        have hN_le : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
        have hεN : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      obtain ⟨⟨hl, hr⟩, _, _⟩ := ht_seq n
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have ht_nhdsNe : Tendsto t_seq atTop (𝓝[≠] u) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_tend, Eventually.of_forall fun n => (ht_seq n).2.2⟩
    have hsl_v : Tendsto (fun n : ℕ => (t_seq n - u)⁻¹ • (γ (t_seq n) - γ u)) atTop (nhds v) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp hd_v
      have hcomp := h1.comp ht_nhdsNe
      simpa only [slope_def_module, Function.comp_def] using hcomp
    have hsl_0 : (fun n : ℕ => (t_seq n - u)⁻¹ • (γ (t_seq n) - γ u)) = fun _ => (0 : Vec3) := by
      ext n i
      rw [(ht_seq n).2.1.2, hγ0, sub_self, smul_zero]
    have hv0 : v = 0 := tendsto_nhds_unique hsl_v (by rw [hsl_0]; exact tendsto_const_nhds)
    refine ⟨hγ0, hv0, ?_⟩
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsl0_γ : Tendsto (fun t : ℝ => t⁻¹ • (γ (u + t) - γ u)) (𝓝[≠] (0 : ℝ)) (nhds 0) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd_v
      rwa [hv0] at h1
    have hnorm0 : Tendsto (fun t : ℝ => 4 * Λ * ‖t⁻¹ • (γ (u + t) - γ u)‖)
        (𝓝[≠] (0 : ℝ)) (nhds 0) := by
      simpa using tendsto_const_nhds.mul hsl0_γ.norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hnorm0)
    let δ_u := min (u - a) (b - u)
    have hδu_pos : 0 < δ_u := lt_min (sub_pos.mpr hu_ioo.1) (sub_pos.mpr hu_ioo.2)
    have hev_in : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < δ_u :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδu_pos |> Filter.mem_of_superset <| fun t ht => by
        simpa [Metric.mem_ball, Real.dist_eq] using ht)
    filter_upwards [hev_in, self_mem_nhdsWithin] with t ht _
    have hut_ab : u + t ∈ Icc a b := by
      rw [abs_lt] at ht
      have h1 : δ_u ≤ u - a := min_le_left _ _
      have h2 : δ_u ≤ b - u := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hγut_cl : γ (u + t) ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      have hb := hmaps (u + t) hut_ab
      rw [Metric.mem_ball, dist_zero_right] at hb
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    have h0_cl : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_closedBall, dist_zero_right]; simp [D.hrx_pos.le]
    have hlip_L := D.hL_trans_lip (γ (u + t)) hγut_cl 0 h0_cl
    rw [D.hL_trans_zero, sub_zero, sub_zero] at hlip_L
    rw [hγ0, D.hL_trans_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, sub_zero]
    calc |t|⁻¹ * |D.L_trans (γ (u + t))|
        ≤ |t|⁻¹ * (4 * Λ * ‖γ (u + t)‖) := mul_le_mul_of_nonneg_left hlip_L (by positivity)
      _ = 4 * Λ * (|t|⁻¹ * ‖γ (u + t)‖) := by ring
  · left
    have hγu_mem : γ u ∈ Metric.ball (0 : Vec3) D.r_x \ {0} :=
      ⟨hmaps u (Ioo_subset_Icc_self hu_ioo), hγ0⟩
    have hopen : IsOpen (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hdiff_L : DifferentiableAt ℝ D.L_trans (γ u) :=
      (D.hL_off_tip_cd.contDiffAt (hopen.mem_nhds hγu_mem)).differentiableAt (by simp)
    exact ⟨hγ0, hdiff_L.hasFDerivAt.comp_hasDerivAt u hd_v⟩


/-- **1D Fundamental Theorem of Calculus for Lipschitz Real Functions (`lipschitzOnWith_real_ftc`)**:
Derived directly from `lipschitzOnWith_vec3_ftc` along `basisVec3 0`. -/
lemma lipschitzOnWith_real_ftc {a b : ℝ} (hab : a ≤ b) {C_lip : NNReal} {f : ℝ → ℝ}
    (hlip : LipschitzOnWith C_lip f (Icc a b)) :
    (∀ᵐ u : ℝ ∂volume, u ∈ Ioo a b → DifferentiableAt ℝ f u ∧ |deriv f u| ≤ C_lip) ∧
    IntervalIntegrable (deriv f) volume a b ∧
    (∫ u in a..b, deriv f u) = f b - f a := by
  let F : ℝ → Vec3 := fun u => (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => if i = 0 then f u else 0)
  have hF_lip : LipschitzOnWith C_lip F (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_
    rw [dist_eq_norm]
    have hsq : ‖F r₁ - F r₂‖ ^ 2 = (f r₁ - f r₂) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : (F r₁ - F r₂) 0 = f r₁ - f r₂ := by dsimp only [F]; simp
      have h1 : (F r₁ - F r₂) 1 = 0 := by dsimp only [F]; simp
      have h2 : (F r₁ - F r₂) 2 = 0 := by dsimp only [F]; simp
      rw [h0, h1, h2]; simp [Real.norm_eq_abs, sq_abs]
    have hnorm : ‖F r₁ - F r₂‖ = |f r₁ - f r₂| := by
      have := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this
    rw [hnorm, ← Real.dist_eq]
    exact hlip.dist_le_mul r₁ hr₁ r₂ hr₂
  obtain ⟨hdiff, hftc⟩ := lipschitzOnWith_vec3_ftc hab hF_lip
  have hF0 : (fun r => F r 0) = f := by ext r; dsimp only [F]; simp
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hdiff] with u hu hu_ioo
    have h0 := (hu hu_ioo).2 0
    rwa [hF0] at h0
  · have h1 := (hftc 0).1
    rwa [hF0] at h1
  · have h2 := (hftc 0).2
    rwa [hF0] at h2

/-- Uniform ball-radius neighborhood inside an open set `U` around any nonempty compact `K ⊆ U`. -/
lemma isCompact_exists_uniform_ball_subset {K U : Set SpacetimePt4}
    (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U) (hsub : K ⊆ U) :
    ∃ δ > 0, ∀ q ∈ K, Metric.ball q δ ⊆ U := by
  have hrad : ∀ q : SpacetimePt4, ∃ r > 0, (q ∈ K → Metric.ball q (2 * r) ⊆ U) := by
    intro q
    by_cases hq : q ∈ K
    · obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp hU q (hsub hq)
      exact ⟨r / 2, half_pos hr, fun _ => by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hrb⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hq h)⟩
  choose r_of hr_pos hr_ball using hrad
  obtain ⟨S, hS_sub, hcov⟩ := hK.elim_nhds_subcover
    (fun q => Metric.ball q (r_of q)) (fun q _ => Metric.ball_mem_nhds q (hr_pos q))
  have hS_ne : S.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨c, hc_S, _⟩ := Set.mem_iUnion₂.mp (hcov hq₀)
    exact ⟨c, hc_S⟩
  let δ := S.inf' hS_ne r_of
  refine ⟨δ, (Finset.lt_inf'_iff hS_ne).mpr (fun c _ => hr_pos c), fun q hq y hy => ?_⟩
  obtain ⟨c, hc_S, hq_c⟩ := Set.mem_iUnion₂.mp (hcov hq)
  have hδ_le : δ ≤ r_of c := Finset.inf'_le r_of hc_S
  apply hr_ball c (hS_sub c hc_S)
  rw [Metric.mem_ball] at hy hq_c ⊢
  linarith [dist_triangle y q c]

/-- **Thickened Synchronous Patch Data (`ThickenedSyncPatchData4`)**:
Packages the open outflow-frustum synchronous patch `P ⊆ T.U_sync` strictly containing the tip `0`
and thickened across `u = D.L_trans x` near `0`, together with quantitative past-invariance of `P`
and `P_old`, vertical downward star-shapedness, compactness and upper semicontinuity of the
truncated synchronous causal past `truncSyncPast4`, the closed-form two-piece synchronous push-up,
and late shrinking-cone preimage convergence into `P_old` near `0`. -/
structure ThickenedSyncPatchData4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R Λ : ℝ) (Φ : SpacetimePt4 → M)
    (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    (T : SynchronousTipVacuumData4 dev R Λ Φ W A D) where
  r_base : ℝ
  u_base : ℝ
  u_slice : ℝ
  C_H : ℝ
  hr_base_pos : 0 < r_base
  hr_base_le : r_base ≤ T.r_sync / 8
  hu_base_lt_slice : u_base < u_slice
  hu_slice_neg : u_slice < 0
  hu_base_ge : - (T.r_sync / 16) ≤ u_base
  hC_H_pos : 0 < C_H
  F_top : SpacetimePt4 → ℝ
  hF_top_cont : ContinuousOn F_top T.U_sync
  P : Set SpacetimePt4
  hP_def :
    P = {z : SpacetimePt4 |
      u_base < z 0 ∧
      ‖spatialPart4 z‖ < r_base - (5 / 4 : ℝ) * (z 0 - u_base) ∧
      F_top z < 0}
  hP_open : IsOpen P
  hP_sub_sync : P ⊆ T.U_sync
  hP_u_lt : ∀ z ∈ P, z 0 < T.r_sync / 8
  htip_mem_P : (0 : SpacetimePt4) ∈ P
  P_old : Set SpacetimePt4
  hP_old_def : P_old = {z : SpacetimePt4 | z ∈ P ∧ z 0 < D.L_trans (spatialPart4 z)}
  hP_old_open : IsOpen P_old
  hP_old_sub_P : P_old ⊆ P
  hP_old_sub_tip : P_old ⊆ D.U_sub_tip
  hlow_in_P_old : ∀ z ∈ P, z 0 ≤ u_slice / 2 → z ∈ P_old
  hpast_P_quant :
    ∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      u_base < u₁ → u₁ ≤ u₂ →
      IsSyncTimeCausalCurve4 T.g_sync T.U_sync u₁ u₂ γ →
      mkSpacetimePt4 u₂ (γ u₂) ∈ P →
      ∀ u ∈ Icc u₁ u₂,
        mkSpacetimePt4 u (γ u) ∈ P ∧
        ‖γ u‖ ≤ (r_base - (5 / 4 : ℝ) * (u - u_base)) -
          ((r_base - (5 / 4 : ℝ) * (u₂ - u_base)) - ‖γ u₂‖) ∧
        F_top (mkSpacetimePt4 u (γ u)) ≤
          Real.exp (- C_H * (u₂ - u)) * F_top (mkSpacetimePt4 u₂ (γ u₂))
  hvert_down_P :
    ∀ z ∈ P, ∀ u ∈ Ioc u_base (z 0), mkSpacetimePt4 u (spatialPart4 z) ∈ P
  hpast_P_old :
    ∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      u_base < u₁ → u₁ ≤ u₂ →
      IsSyncTimeCausalCurve4 T.g_sync P u₁ u₂ γ →
      mkSpacetimePt4 u₂ (γ u₂) ∈ P_old →
      ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ P_old
  hgraph_exit_on_causal :
    ∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      IsSyncTimeCausalCurve4 T.g_sync P u₁ u₂ γ →
      mkSpacetimePt4 u₁ (γ u₁) ∈ P_old →
      mkSpacetimePt4 u₂ (γ u₂) ∉ P_old →
      ∃ u_star ∈ Ioc u₁ u₂,
        u_star = D.L_trans (γ u_star) ∧
        ∀ u ∈ Ico u₁ u_star, mkSpacetimePt4 u (γ u) ∈ P_old
  truncSyncPast4 : SpacetimePt4 → Set SpacetimePt4
  htruncPast_def :
    ∀ z₀ : SpacetimePt4,
      truncSyncPast4 z₀ =
        {z : SpacetimePt4 | z ∈ P ∧ u_slice ≤ z 0 ∧ z 0 ≤ z₀ 0 ∧
          ∃ γ : ℝ → Vec3,
            IsSyncTimeCausalCurve4 T.g_sync P (z 0) (z₀ 0) γ ∧
            γ (z 0) = spatialPart4 z ∧ γ (z₀ 0) = spatialPart4 z₀}
  htruncPast_compact : ∀ z₀ ∈ P, IsCompact (truncSyncPast4 z₀)
  htruncPast_sub_P : ∀ z₀ ∈ P, truncSyncPast4 z₀ ⊆ P
  htruncPast_vert :
    ∀ z₀ ∈ P, ∀ z ∈ truncSyncPast4 z₀, ∀ u ∈ Icc u_slice (z 0),
      mkSpacetimePt4 u (spatialPart4 z) ∈ truncSyncPast4 z₀
  htruncPast_usc :
    ∀ z₀ ∈ P, ∀ W_open : Set SpacetimePt4,
      IsOpen W_open → truncSyncPast4 z₀ ⊆ W_open →
      ∃ δ > 0, Metric.ball z₀ δ ⊆ P ∧
        ∀ z₁ ∈ Metric.ball z₀ δ, truncSyncPast4 z₁ ⊆ W_open
  hsync_pushup :
    ∀ p ∈ P, u_slice ≤ p 0 → ∀ z ∈ truncSyncPast4 p,
      ∀ η > 0, u_base < z 0 - η →
        mkSpacetimePt4 (z 0 - η) (spatialPart4 z) ∈ P ∧
        ∃ δ_near > 0, Metric.ball p δ_near ⊆ P ∧
          ∀ p₁ ∈ Metric.ball p δ_near,
            ∃ (a_seg b_seg : ℝ) (σ : ℝ → SpacetimePt4),
              a_seg < b_seg ∧
              IsSyncFutureCausalSeg4 T.g_sync P a_seg b_seg σ ∧
              σ a_seg = mkSpacetimePt4 (z 0 - η) (spatialPart4 z) ∧
              σ b_seg = p₁
  hlate_cone_in_P_old :
    ∀ U₀ ∈ nhds (0 : SpacetimePt4),
      ∃ a > 0, a ≤ R ∧
        ∀ q ∈ fullOpenCone4 a,
          ∃ z ∈ P_old ∩ U₀, D.tipToConeMap z = q


/-! ### Modular Helpers for `exists_thickenedSyncPatchData4` -/

private lemma mkSpacetimePt4_norm_le_add (u : ℝ) (x : Vec3) :
    ‖mkSpacetimePt4 u x‖ ≤ |u| + ‖x‖ := by
  have hsq : ‖mkSpacetimePt4 u x‖ ^ 2 = u ^ 2 + ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_three]
    have h0 : (mkSpacetimePt4 u x) 0 = u := rfl
    have h1 : (mkSpacetimePt4 u x) 1 = x 0 := rfl
    have h2 : (mkSpacetimePt4 u x) 2 = x 1 := rfl
    have h3 : (mkSpacetimePt4 u x) 3 = x 2 := rfl
    rw [h0, h1, h2, h3]; simp only [Real.norm_eq_abs, sq_abs]; ring
  have hnn : 0 ≤ |u| + ‖x‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnn, hsq]
  nlinarith [abs_nonneg u, norm_nonneg x, sq_abs u]

private lemma mkSpacetimePt4_sub_norm_le_add (t₁ t₂ : ℝ) (x₁ x₂ : Vec3) :
    ‖mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂‖ ≤ |t₁ - t₂| + ‖x₁ - x₂‖ := by
  have hsq : ‖mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂‖ ^ 2 =
      (t₁ - t₂) ^ 2 + ‖x₁ - x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_three]
    have h0 : (mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂) 0 = t₁ - t₂ := rfl
    have h1 : (mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂) 1 = (x₁ - x₂) 0 := rfl
    have h2 : (mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂) 2 = (x₁ - x₂) 1 := rfl
    have h3 : (mkSpacetimePt4 t₁ x₁ - mkSpacetimePt4 t₂ x₂) 3 = (x₁ - x₂) 2 := rfl
    rw [h0, h1, h2, h3]; simp only [Real.norm_eq_abs, sq_abs]; ring
  have hnn : 0 ≤ |t₁ - t₂| + ‖x₁ - x₂‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnn, hsq]
  nlinarith [abs_nonneg (t₁ - t₂), norm_nonneg (x₁ - x₂), sq_abs (t₁ - t₂)]

private lemma spatialPart4_norm_le_self (q : SpacetimePt4) :
    ‖spatialPart4 q‖ ≤ ‖q‖ := by
  have hsq : ‖spatialPart4 q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_three]
    have h0 : 0 ≤ ‖q 0‖ ^ 2 := sq_nonneg _
    have h1 : (spatialPart4 q) 0 = q 1 := rfl
    have h2 : (spatialPart4 q) 1 = q 2 := rfl
    have h3 : (spatialPart4 q) 2 = q 3 := rfl
    rw [h1, h2, h3]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma spatialPart4_sub_eq (p q : SpacetimePt4) :
    spatialPart4 (p - q) = spatialPart4 p - spatialPart4 q := by
  ext i; rfl

private lemma hasDerivAt_exp_const_mul (c s : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (c * r)) (c * Real.exp (c * s)) s := by
  have h1 : HasDerivAt (fun r : ℝ => c * r) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  have h2 := h1.exp
  rw [mul_comm] at h2
  exact h2

private lemma hasDerivAt_uc_push (u_z u_p Δu c₀ M_push p1_0 τ : ℝ) :
    HasDerivAt
      (fun r : ℝ =>
        r - c₀ * (Real.exp (M_push * (u_p - r)) - 1) + ((r - u_z) / Δu) * (p1_0 - u_p))
      (1 + c₀ * M_push * Real.exp (M_push * (u_p - τ)) + (p1_0 - u_p) / Δu) τ := by
  have h_aff : HasDerivAt (fun r : ℝ => M_push * (u_p - r)) (- M_push) τ := by
    have hsub : HasDerivAt (fun r : ℝ => u_p - r) (0 - 1) τ :=
      (hasDerivAt_const τ u_p).sub (hasDerivAt_id τ)
    have hm := hsub.const_mul M_push
    simpa [show M_push * (0 - 1) = - M_push by ring] using hm
  have h_exp : HasDerivAt (fun r : ℝ => c₀ * (Real.exp (M_push * (u_p - r)) - 1))
      (- (c₀ * M_push * Real.exp (M_push * (u_p - τ)))) τ := by
    have he := (h_aff.exp.sub_const 1).const_mul c₀
    have hval : c₀ * (Real.exp (M_push * (u_p - τ)) * (- M_push)) =
        - (c₀ * M_push * Real.exp (M_push * (u_p - τ))) := by ring
    rwa [hval] at he
  have h_lin : HasDerivAt (fun r : ℝ => ((r - u_z) / Δu) * (p1_0 - u_p))
      ((p1_0 - u_p) / Δu) τ := by
    have ha : HasDerivAt (fun r : ℝ => ((r - u_z) / Δu) * (p1_0 - u_p))
        (Δu⁻¹ * (p1_0 - u_p)) τ := by
      simpa using (((hasDerivAt_id τ).sub_const u_z).div_const Δu).mul_const (p1_0 - u_p)
    have hval : Δu⁻¹ * (p1_0 - u_p) = (p1_0 - u_p) / Δu := by ring
    rwa [hval] at ha
  have htot : HasDerivAt
      (fun r : ℝ => r - c₀ * (Real.exp (M_push * (u_p - r)) - 1) + ((r - u_z) / Δu) * (p1_0 - u_p))
      (1 - (- (c₀ * M_push * Real.exp (M_push * (u_p - τ)))) + (p1_0 - u_p) / Δu) τ :=
    ((hasDerivAt_id τ).sub h_exp).add h_lin
  have hval : 1 - (- (c₀ * M_push * Real.exp (M_push * (u_p - τ)))) + (p1_0 - u_p) / Δu =
      1 + c₀ * M_push * Real.exp (M_push * (u_p - τ)) + (p1_0 - u_p) / Δu := by ring
  rwa [hval] at htot

private lemma differential_barrier_neg_1d {C_H u₁ u₂ : ℝ} {C_lip : NNReal} {g_fn : ℝ → ℝ}
    (_hCH_pos : 0 < C_H) (_hu12 : u₁ ≤ u₂)
    (hglip : LipschitzOnWith C_lip g_fn (Icc u₁ u₂))
    (hg2_neg : g_fn u₂ < 0)
    (hderiv_ae : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁ u₂ → - C_H * |g_fn u| ≤ deriv g_fn u) :
    ∀ u ∈ Icc u₁ u₂, g_fn u ≤ Real.exp (- C_H * (u₂ - u)) * g_fn u₂ := by
  let E_fn : ℝ → ℝ := fun s => Real.exp (- C_H * s)
  let H_fn : ℝ → ℝ := fun s => E_fn s * g_fn s
  have hE_cd : ContDiff ℝ (⊤ : ℕ∞) E_fn :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨C_Hlip, hH_lip⟩ : ∃ C_Hlip : NNReal, LipschitzOnWith C_Hlip H_fn (Icc u₁ u₂) := by
    obtain ⟨B_E, hBE⟩ := isCompact_Icc (a := u₁) (b := u₂).exists_bound_of_continuousOn
      hE_cd.continuous.norm.continuousOn
    obtain ⟨B_dE, hBdE⟩ := isCompact_Icc (a := u₁) (b := u₂).exists_bound_of_continuousOn
      ((hE_cd.continuous_deriv (by simp)).norm.continuousOn)
    obtain ⟨B_g, hBg⟩ := isCompact_Icc (a := u₁) (b := u₂).exists_bound_of_continuousOn
      hglip.continuousOn.norm
    let M_E : ℝ := max B_E (0 : ℝ)
    let M_dE : ℝ := max B_dE (0 : ℝ)
    let M_g : ℝ := max B_g (0 : ℝ)
    let K_tot : ℝ := M_E * (C_lip : ℝ) + M_g * M_dE
    have hK_nn : 0 ≤ K_tot := by positivity
    let C_nn : NNReal := ⟨K_tot, hK_nn⟩
    refine ⟨C_nn, LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_⟩
    change dist (H_fn r₁) (H_fn r₂) ≤ K_tot * dist r₁ r₂
    rw [Real.dist_eq, Real.dist_eq]
    have hsplit : H_fn r₁ - H_fn r₂ = E_fn r₁ * (g_fn r₁ - g_fn r₂) + g_fn r₂ * (E_fn r₁ - E_fn r₂) := by
      dsimp only [H_fn]; ring
    rw [hsplit]
    have hEr1 : |E_fn r₁| ≤ M_E := le_trans (by simpa [Real.norm_eq_abs] using hBE r₁ hr₁) (le_max_left _ _)
    have hgr2 : |g_fn r₂| ≤ M_g := le_trans (by simpa [Real.norm_eq_abs] using hBg r₂ hr₂) (le_max_left _ _)
    have hg_d : |g_fn r₁ - g_fn r₂| ≤ (C_lip : ℝ) * |r₁ - r₂| := by
      simpa only [Real.dist_eq] using hglip.dist_le_mul r₁ hr₁ r₂ hr₂
    have hE_d : |E_fn r₁ - E_fn r₂| ≤ M_dE * |r₁ - r₂| := by
      have hm := (convex_Icc u₁ u₂).norm_image_sub_le_of_norm_deriv_le (C := M_dE)
        (fun s _ => (hE_cd.differentiable (by simp)) s)
        (fun s hs => le_trans (by simpa [norm_norm] using hBdE s hs) (le_max_left B_dE (0 : ℝ)))
        hr₂ hr₁
      simpa [Real.norm_eq_abs] using hm
    have htri := abs_add_le (E_fn r₁ * (g_fn r₁ - g_fn r₂)) (g_fn r₂ * (E_fn r₁ - E_fn r₂))
    rw [abs_mul, abs_mul] at htri
    have hm1 : |E_fn r₁| * |g_fn r₁ - g_fn r₂| ≤ M_E * ((C_lip : ℝ) * |r₁ - r₂|) :=
      mul_le_mul hEr1 hg_d (abs_nonneg _) (le_max_right _ _)
    have hm2 : |g_fn r₂| * |E_fn r₁ - E_fn r₂| ≤ M_g * (M_dE * |r₁ - r₂|) :=
      mul_le_mul hgr2 hE_d (abs_nonneg _) (le_max_right _ _)
    have hsum : M_E * ((C_lip : ℝ) * |r₁ - r₂|) + M_g * (M_dE * |r₁ - r₂|) = K_tot * |r₁ - r₂| := by
      dsimp only [K_tot]; ring
    linarith
  have hmono_nonpos : ∀ s₁ s₂ : ℝ, u₁ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u₂ →
      (∀ s ∈ Icc s₁ s₂, g_fn s ≤ 0) → H_fn s₁ ≤ H_fn s₂ := by
    intro s₁ s₂ hs1 hs12 hs2 hgnp
    have hH_sub : LipschitzOnWith C_Hlip H_fn (Icc s₁ s₂) :=
      hH_lip.mono fun s hs => ⟨le_trans hs1 hs.1, le_trans hs.2 hs2⟩
    have hg_sub : LipschitzOnWith C_lip g_fn (Icc s₁ s₂) :=
      hglip.mono fun s hs => ⟨le_trans hs1 hs.1, le_trans hs.2 hs2⟩
    obtain ⟨_, _, hftc_H⟩ := lipschitzOnWith_real_ftc hs12 hH_sub
    obtain ⟨hg_diff_ae, _, _⟩ := lipschitzOnWith_real_ftc hs12 hg_sub
    have hdiff_ge0 : 0 ≤ H_fn s₂ - H_fn s₁ := by
      rw [← hftc_H, intervalIntegral.integral_of_le hs12]
      refine integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
      have hne_s2 : ∀ᵐ s : ℝ ∂volume, s ≠ s₂ := by simp [ae_iff, measure_singleton]
      filter_upwards [hg_diff_ae, hderiv_ae, hne_s2] with s hgd hbd hne hs_ioc
      have hs_ioo : s ∈ Ioo s₁ s₂ := ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hne⟩
      have hs_big : s ∈ Ioo u₁ u₂ := ⟨lt_of_le_of_lt hs1 hs_ioo.1, lt_of_lt_of_le hs_ioo.2 hs2⟩
      have hE_hd : HasDerivAt E_fn (- C_H * E_fn s) s :=
        hasDerivAt_exp_const_mul (- C_H) s
      have hH_hd : HasDerivAt H_fn ((- C_H * E_fn s) * g_fn s + E_fn s * deriv g_fn s) s :=
        hE_hd.mul (hgd hs_ioo).1.hasDerivAt
      rw [hH_hd.deriv]
      change 0 ≤ (- C_H * E_fn s) * g_fn s + E_fn s * deriv g_fn s
      have hg_le0 : g_fn s ≤ 0 := hgnp s (Ioo_subset_Icc_self hs_ioo)
      have habs_g : |g_fn s| = - g_fn s := abs_of_nonpos hg_le0
      have hdg := hbd hs_big
      rw [habs_g] at hdg
      have hE_pos : 0 < E_fn s := Real.exp_pos _
      nlinarith
    linarith
  have hall_neg : ∀ s ∈ Icc u₁ u₂, g_fn s ≤ 0 := by
    by_contra hnot
    have hex_nn : ∃ s ∈ Icc u₁ u₂, 0 ≤ g_fn s := by
      rcases Set.not_subset.mp (fun hsub => hnot fun s hs => hsub hs) with ⟨s, hs, hng⟩
      exact ⟨s, hs, le_of_not_ge hng⟩
    let S_nn : Set ℝ := {s ∈ Icc u₁ u₂ | 0 ≤ g_fn s}
    obtain ⟨s₀, hs₀_Icc, hs₀_nn⟩ := hex_nn
    have hS_ne : S_nn.Nonempty := ⟨s₀, hs₀_Icc, hs₀_nn⟩
    have hS_bdd : BddAbove S_nn := ⟨u₂, fun s hs => hs.1.2⟩
    have hS_closed : IsClosed S_nn :=
      hglip.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let u_z : ℝ := sSup S_nn
    have huz_mem : u_z ∈ S_nn := hS_closed.csSup_mem hS_ne hS_bdd
    have huz_lt_u2 : u_z < u₂ :=
      lt_of_le_of_ne huz_mem.1.2 fun heq => by linarith [huz_mem.2, heq ▸ hg2_neg]
    have hgnp_right : ∀ s ∈ Icc u_z u₂, g_fn s ≤ 0 := by
      intro s hs
      by_cases heq : s = u_z
      · subst heq
        by_contra hgt0
        have hpos : 0 < g_fn u_z := lt_of_not_ge hgt0
        obtain ⟨δ_c, hδc_pos, hδc⟩ := Metric.continuousWithinAt_iff.mp
          (hglip.continuousOn u_z huz_mem.1) (g_fn u_z / 2) (half_pos hpos)
        let step_c : ℝ := min (δ_c / 2) ((u₂ - u_z) / 2)
        have hstep_pos : 0 < step_c := lt_min (half_pos hδc_pos) (half_pos (sub_pos.mpr huz_lt_u2))
        have hstep_le1 : step_c ≤ δ_c / 2 := min_le_left _ _
        have hstep_le2 : step_c ≤ (u₂ - u_z) / 2 := min_le_right _ _
        let s_try := u_z + step_c
        have hst_gt : u_z < s_try := by change u_z < u_z + step_c; linarith
        have hst_Icc : s_try ∈ Icc u₁ u₂ :=
          ⟨le_trans huz_mem.1.1 hst_gt.le, by change u_z + step_c ≤ u₂; linarith⟩
        have hd_lt : dist s_try u_z < δ_c := by
          rw [Real.dist_eq, show s_try - u_z = step_c by dsimp only [s_try]; ring,
            abs_of_pos hstep_pos]
          linarith
        have hval := hδc hst_Icc hd_lt
        rw [Real.dist_eq] at hval
        have hst_nn : 0 ≤ g_fn s_try := by linarith [(abs_lt.mp hval).1]
        have hle_sup : s_try ≤ u_z := le_csSup hS_bdd ⟨hst_Icc, hst_nn⟩
        linarith
      · by_contra hnot_le
        have hle_sup : s ≤ u_z := le_csSup hS_bdd
          ⟨⟨le_trans huz_mem.1.1 hs.1, hs.2⟩, le_of_not_ge hnot_le⟩
        exact heq (le_antisymm hle_sup hs.1)
    have hH_le := hmono_nonpos u_z u₂ huz_mem.1.1 huz_lt_u2.le le_rfl hgnp_right
    have hgz0 : g_fn u_z = 0 := le_antisymm (hgnp_right u_z ⟨le_rfl, huz_lt_u2.le⟩) huz_mem.2
    dsimp only [H_fn] at hH_le
    rw [hgz0, mul_zero] at hH_le
    have hE2_pos : 0 < E_fn u₂ := Real.exp_pos _
    nlinarith
  intro u hu
  have hH_le := hmono_nonpos u u₂ hu.1 hu.2 le_rfl (fun s hs => hall_neg s ⟨le_trans hu.1 hs.1, hs.2⟩)
  dsimp only [H_fn, E_fn] at hH_le
  have hEu_pos : 0 < Real.exp (C_H * u) := Real.exp_pos _
  have hm := mul_le_mul_of_nonneg_left hH_le hEu_pos.le
  have hl : Real.exp (C_H * u) * (Real.exp (- C_H * u) * g_fn u) = g_fn u := by
    rw [← mul_assoc, ← Real.exp_add, show C_H * u + - C_H * u = 0 by ring, Real.exp_zero, one_mul]
  have hr : Real.exp (C_H * u) * (Real.exp (- C_H * u₂) * g_fn u₂) =
      Real.exp (- C_H * (u₂ - u)) * g_fn u₂ := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rwa [hl, hr] at hm

private structure ThickenedSyncSetup4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R Λ : ℝ) (Φ : SpacetimePt4 → M)
    (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    (T : SynchronousTipVacuumData4 dev R Λ Φ W A D) where
  r_base : ℝ
  u_base : ℝ
  u_slice : ℝ
  C_H : ℝ
  r_chi : ℝ
  χ : Vec3 → ℝ
  B_dχ : ℝ
  μ_ann : ℝ
  K₂ : ℝ
  E_exp_max : ℝ
  b₀ : ℝ
  F_top : SpacetimePt4 → ℝ
  P : Set SpacetimePt4
  P_old : Set SpacetimePt4
  hr_base_def : r_base = T.r_sync / 8
  hu_base_def : u_base = - (T.r_sync / 32)
  hu_slice_def : u_slice = - (T.r_sync / 64)
  hr_base_pos : 0 < r_base
  hu_base_lt_slice : u_base < u_slice
  hu_slice_neg : u_slice < 0
  hu_base_ge : - (T.r_sync / 16) ≤ u_base
  hr_base_lt_rx : r_base < D.r_x
  hC_H_pos : 0 < C_H
  hK2_def : K₂ = C_H + 1
  hK2_pos : 0 < K₂
  hEexp_def : E_exp_max = Real.exp (K₂ * (- u_base))
  hEexp_pos : 0 < E_exp_max
  hb0_pos : 0 < b₀
  hBdχ_pos : 0 < B_dχ
  hμ_ann_pos : 0 < μ_ann
  hμ_ann_le : μ_ann ≤ 1 / 4
  hb0_exp_ann : b₀ * E_exp_max * (C_H + 2 * B_dχ + 1) ≤ μ_ann / 2
  hH_quad_lip :
    ∀ z₁ ∈ Metric.closedBall (0 : SpacetimePt4) (T.r_sync / 2),
      ∀ z₂ ∈ Metric.closedBall (0 : SpacetimePt4) (T.r_sync / 2),
        ∀ w : Fin 3 → ℝ,
          (∑ i : Fin 3, (w i) ^ 2 ≤ 4) →
          |dotProduct w ((admSpatialBlock4 T.g_sync z₁).mulVec w) -
            dotProduct w ((admSpatialBlock4 T.g_sync z₂).mulVec w)| ≤
            C_H * ‖z₁ - z₂‖
  hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ
  hχ_01 : ∀ x : Vec3, 0 ≤ χ x ∧ χ x ≤ 1
  hχ_one : ∀ x : Vec3, ‖x‖ ≤ r_chi / 2 → χ x = 1
  hχ_fderiv_zero_inner : ∀ x : Vec3, ‖x‖ ≤ r_chi / 2 → fderiv ℝ χ x = 0
  hBdχ_bd : ∀ x ∈ Metric.closedBall (0 : Vec3) r_base, ‖fderiv ℝ χ x‖ ≤ B_dχ
  hL_cont_rx : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) D.r_x)
  hμ_ann_bd :
    ∀ x ∈ Metric.closedBall (0 : Vec3) r_base ∩ {x : Vec3 | r_chi / 2 ≤ ‖x‖},
      ∀ w : Vec3,
        |(fderiv ℝ D.L_trans x) w| ≤
          (1 - μ_ann) * Real.sqrt
            (dotProduct (fun i => w i)
              ((admSpatialBlock4 D.g_bar (mkSpacetimePt4 (D.L_trans x) x)).mulVec
                (fun i => w i)))
  hF_top_def :
    ∀ z : SpacetimePt4,
      F_top z = z 0 - D.L_trans (spatialPart4 z) - b₀ * Real.exp (- K₂ * (z 0)) * χ (spatialPart4 z)
  hF_top_cont : ContinuousOn F_top T.U_sync
  hP_def :
    P = {z : SpacetimePt4 |
      u_base < z 0 ∧
      ‖spatialPart4 z‖ < r_base - (5 / 4 : ℝ) * (z 0 - u_base) ∧
      F_top z < 0}
  hP_u_lt : ∀ z ∈ P, z 0 < T.r_sync / 8
  hP_sub_Khalf : P ⊆ Metric.closedBall (0 : SpacetimePt4) (T.r_sync / 2)
  hP_sub_sync : P ⊆ T.U_sync
  hP_open : IsOpen P
  htip_mem_P : (0 : SpacetimePt4) ∈ P
  hP_old_def : P_old = {z : SpacetimePt4 | z ∈ P ∧ z 0 < D.L_trans (spatialPart4 z)}
  hP_old_open : IsOpen P_old
  hP_old_sub_tip : P_old ⊆ D.U_sub_tip
  hlow_in_P_old : ∀ z ∈ P, z 0 ≤ u_slice / 2 → z ∈ P_old

private lemma exists_thickenedSyncSetup4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    (T : SynchronousTipVacuumData4 dev R Λ Φ W A D) :
    Nonempty (ThickenedSyncSetup4 dev R Λ Φ W A D T) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hrs_pos : 0 < T.r_sync := T.hr_sync_pos
  let r_base : ℝ := T.r_sync / 8
  let u_base : ℝ := - (T.r_sync / 32)
  let u_slice : ℝ := - (T.r_sync / 64)
  have hr_base_pos : 0 < r_base := by positivity
  have hu_base_lt_slice : u_base < u_slice := by
    change - (T.r_sync / 32) < - (T.r_sync / 64); linarith
  have hu_slice_neg : u_slice < 0 := by
    change - (T.r_sync / 64) < 0; linarith
  have hu_base_ge : - (T.r_sync / 16) ≤ u_base := by
    change - (T.r_sync / 16) ≤ - (T.r_sync / 32); linarith
  let K_half : Set SpacetimePt4 := Metric.closedBall (0 : SpacetimePt4) (T.r_sync / 2)
  have hKhalf_comp : IsCompact K_half := isCompact_closedBall _ _
  have hKhalf_conv : Convex ℝ K_half := convex_closedBall _ _
  have hKhalf_sub : K_half ⊆ T.U_sync := by
    rw [T.hU_sync_def]; exact Metric.closedBall_subset_ball (half_lt_self hrs_pos)
  have hex_LH : ∃ L_H : ℝ, 0 < L_H ∧
      ∀ z₁ ∈ K_half, ∀ z₂ ∈ K_half, ∀ i j : Fin 3,
        |admSpatialBlock4 T.g_sync z₁ i j - admSpatialBlock4 T.g_sync z₂ i j| ≤
          L_H * ‖z₁ - z₂‖ := by
    have hcd_ij : ∀ i j : Fin 3,
        ∃ B_ij : ℝ, 0 ≤ B_ij ∧ ∀ z ∈ K_half,
          ‖fderiv ℝ (fun q => admSpatialBlock4 T.g_sync q i j) z‖ ≤ B_ij := by
      intro i j
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => T.g_sync q (spatialIdx4 i) (spatialIdx4 j)) T.U_sync :=
        T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)
      have hcont_fd : ContinuousOn
          (fun z => ‖fderiv ℝ (fun q => T.g_sync q (spatialIdx4 i) (spatialIdx4 j)) z‖) K_half := by
        have hc1 : ContDiffOn ℝ 1 (fun q => T.g_sync q (spatialIdx4 i) (spatialIdx4 j)) T.U_sync :=
          hcd.of_le (by simp)
        exact ((hc1.continuousOn_fderiv_of_isOpen T.hU_sync_open le_rfl).mono hKhalf_sub).norm
      obtain ⟨B, hB⟩ := hKhalf_comp.exists_bound_of_continuousOn hcont_fd
      refine ⟨max B 0, le_max_right _ _, fun z hz => ?_⟩
      have h1 : ‖fderiv ℝ (fun q => T.g_sync q (spatialIdx4 i) (spatialIdx4 j)) z‖ ≤ B := by
        simpa [norm_norm] using hB z hz
      exact le_trans h1 (le_max_left _ _)
    choose B_ij hBij_nn hBij_bd using hcd_ij
    let L_H : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, B_ij i j
    have hLH_pos : 0 < L_H := by
      have h0 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, B_ij i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hBij_nn i j
      change 0 < 1 + ∑ i : Fin 3, ∑ j : Fin 3, B_ij i j; linarith
    refine ⟨L_H, hLH_pos, fun z₁ hz₁ z₂ hz₂ i j => ?_⟩
    have hdiff_on : ∀ z ∈ K_half,
        DifferentiableAt ℝ (fun q => T.g_sync q (spatialIdx4 i) (spatialIdx4 j)) z := fun z hz =>
      ((T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)).contDiffAt
        (T.hU_sync_open.mem_nhds (hKhalf_sub hz))).differentiableAt (by simp)
    have hmvt := hKhalf_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hdiff_on z hz) (fun z hz => hBij_bd i j z hz) hz₂ hz₁
    rw [Real.norm_eq_abs] at hmvt
    have hle_L : B_ij i j ≤ L_H := by
      have h1 : B_ij i j ≤ ∑ k : Fin 3, B_ij i k :=
        Finset.single_le_sum (fun k _ => hBij_nn i k) (Finset.mem_univ j)
      have h2 : (∑ k : Fin 3, B_ij i k) ≤ ∑ a : Fin 3, ∑ k : Fin 3, B_ij a k :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun k _ => hBij_nn a k) (Finset.mem_univ i)
      change B_ij i j ≤ 1 + ∑ a : Fin 3, ∑ k : Fin 3, B_ij a k; linarith
    exact le_trans hmvt (mul_le_mul_of_nonneg_right hle_L (norm_nonneg _))
  obtain ⟨L_H, hLH_pos, hLH_lip⟩ := hex_LH
  let C_H : ℝ := 36 * L_H + 1
  have hC_H_pos : 0 < C_H := by positivity
  have hH_quad_lip : ∀ z₁ ∈ K_half, ∀ z₂ ∈ K_half, ∀ w : Fin 3 → ℝ,
      (∑ i : Fin 3, (w i) ^ 2 ≤ 4) →
      |dotProduct w ((admSpatialBlock4 T.g_sync z₁).mulVec w) -
        dotProduct w ((admSpatialBlock4 T.g_sync z₂).mulVec w)| ≤
        C_H * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂ w hw_sq
    have hexp : dotProduct w ((admSpatialBlock4 T.g_sync z₁).mulVec w) -
        dotProduct w ((admSpatialBlock4 T.g_sync z₂).mulVec w) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (w i * w j) * (admSpatialBlock4 T.g_sync z₁ i j - admSpatialBlock4 T.g_sync z₂ i j) := by
      dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_three]; ring
    rw [hexp]
    calc |∑ i : Fin 3, ∑ j : Fin 3,
            (w i * w j) * (admSpatialBlock4 T.g_sync z₁ i j - admSpatialBlock4 T.g_sync z₂ i j)|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            |w i * w j| * |admSpatialBlock4 T.g_sync z₁ i j - admSpatialBlock4 T.g_sync z₂ i j| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 4 * (L_H * ‖z₁ - z₂‖) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hi : (w i) ^ 2 ≤ 4 := le_trans
            (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hw_sq
          have hj : (w j) ^ 2 ≤ 4 := le_trans
            (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hw_sq
          have hij : |w i * w j| ≤ 4 := by
            rw [abs_le]
            exact ⟨by nlinarith [sq_nonneg (w i + w j)], by nlinarith [sq_nonneg (w i - w j)]⟩
          exact mul_le_mul hij (hLH_lip z₁ hz₁ z₂ hz₂ i j) (abs_nonneg _) (by norm_num)
      _ = 36 * L_H * ‖z₁ - z₂‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ C_H * ‖z₁ - z₂‖ := by
          change 36 * L_H * ‖z₁ - z₂‖ ≤ (36 * L_H + 1) * ‖z₁ - z₂‖
          nlinarith [norm_nonneg (z₁ - z₂)]
  let r_chi : ℝ := min (T.r_sync / 128) ((- u_slice) / (32 * Λ))
  have hr_chi_pos : 0 < r_chi :=
    lt_min (by positivity) (div_pos (neg_pos.mpr hu_slice_neg) (by positivity))
  have hr_chi_le_base2 : r_chi ≤ r_base / 2 :=
    le_trans (min_le_left _ _) (by change T.r_sync / 128 ≤ (T.r_sync / 8) / 2; linarith)
  let r_sq : ℝ := (r_chi / 2) ^ 2
  have hr_sq_pos : 0 < r_sq := sq_pos_of_pos (half_pos hr_chi_pos)
  obtain ⟨hbox_cd, hbox_01, hbox_one, hbox_zero⟩ := boxCutoff1D_props hr_sq_pos
  let χ : Vec3 → ℝ := fun x => boxCutoff1D r_sq (rweNormSq3 x)
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := hbox_cd.comp contDiff_rweNormSq3
  have hχ_01 : ∀ x : Vec3, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => hbox_01 (rweNormSq3 x)
  have hχ_one : ∀ x : Vec3, ‖x‖ ≤ r_chi / 2 → χ x = 1 := by
    intro x hx
    apply hbox_one
    rw [rweNormSq3_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hχ_zero : ∀ x : Vec3, r_chi ≤ ‖x‖ → χ x = 0 := by
    intro x hx
    apply hbox_zero
    rw [rweNormSq3_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
    have hsq : r_chi ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hr_chi_pos.le hx 2
    change 2 * ((r_chi / 2) ^ 2) ≤ ‖x‖ ^ 2
    nlinarith
  have hχ_fderiv_zero_inner : ∀ x : Vec3, ‖x‖ ≤ r_chi / 2 → fderiv ℝ χ x = 0 := by
    have hball_zero : ∀ x ∈ Metric.ball (0 : Vec3) (r_chi / 2), fderiv ℝ χ x = 0 := by
      intro x hx
      have hev : χ =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact hχ_one y hy.le
      rw [hev.fderiv_eq]; simp
    have hcont_fd : Continuous (fderiv ℝ χ) := hχ_cd.continuous_fderiv (by simp)
    intro x hx
    by_cases hlt : ‖x‖ < r_chi / 2
    · exact hball_zero x (by rwa [Metric.mem_ball, dist_zero_right])
    · have heq_n : ‖x‖ = r_chi / 2 := le_antisymm hx (not_lt.mp hlt)
      let x_seq : ℕ → Vec3 := fun n => (((n : ℝ) + 1) / ((n : ℝ) + 2)) • x
      have hxt : Tendsto x_seq atTop (nhds x) := by
        have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (nhds 1) := by
          have hrew : (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
              fun n : ℕ => 1 - 1 / ((n : ℝ) + 2) := by
            ext n; have : (n : ℝ) + 2 ≠ 0 := by positivity
            field_simp [this]; ring
          rw [hrew]
          have hi : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
            simpa [one_div, Function.comp_def] using
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub hi
        simpa using hrat.smul_const x
      have hev0 : (fun n : ℕ => fderiv ℝ χ (x_seq n)) = fun _ => (0 : Vec3 →L[ℝ] ℝ) := by
        ext n v
        have hlt_n : ‖x_seq n‖ < r_chi / 2 := by
          have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := (div_lt_one hpos2).mpr (by linarith)
          change ‖(((n : ℝ) + 1) / ((n : ℝ) + 2)) • x‖ < r_chi / 2
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos1.le hpos2.le), heq_n]
          nlinarith [hr_chi_pos]
        rw [hball_zero (x_seq n) (by rwa [Metric.mem_ball, dist_zero_right])]
      have ht_fd : Tendsto (fun n : ℕ => fderiv ℝ χ (x_seq n)) atTop (nhds (fderiv ℝ χ x)) :=
        (hcont_fd.tendsto x).comp hxt
      exact tendsto_nhds_unique ht_fd (by rw [hev0]; exact tendsto_const_nhds)
  obtain ⟨B_dχ_raw, hBdχ_raw⟩ :=
    (isCompact_closedBall (0 : Vec3) r_base).exists_bound_of_continuousOn
      ((hχ_cd.continuous_fderiv (by simp)).norm.continuousOn)
  let B_dχ : ℝ := max B_dχ_raw 1
  have hBdχ_pos : 0 < B_dχ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBdχ_bd : ∀ x ∈ Metric.closedBall (0 : Vec3) r_base, ‖fderiv ℝ χ x‖ ≤ B_dχ := by
    intro x hx
    have h1 : ‖fderiv ℝ χ x‖ ≤ B_dχ_raw := by simpa [norm_norm] using hBdχ_raw x hx
    exact le_trans h1 (le_max_left _ _)
  let A_ann : Set Vec3 :=
    Metric.closedBall (0 : Vec3) r_base ∩ {x : Vec3 | r_chi / 2 ≤ ‖x‖}
  have hA_ann_comp : IsCompact A_ann :=
    (isCompact_closedBall (0 : Vec3) r_base).inter_right (isClosed_le continuous_const continuous_norm)
  have hr_base_lt_rx : r_base < D.r_x := by
    change T.r_sync / 8 < D.r_x; linarith [T.hr_sync_le_rx, D.hrx_pos, hrs_pos]
  have hA_ann_sub : A_ann ⊆ Metric.ball (0 : Vec3) D.r_x \ {0} := by
    intro x ⟨hx1, hx2⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx1
    refine ⟨?_, fun h0 => by change r_chi / 2 ≤ ‖x‖ at hx2; rw [h0, norm_zero] at hx2; linarith [hr_chi_pos]⟩
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hL_cont_rx : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) D.r_x) := by
    refine Metric.continuousOn_iff.mpr fun x₁ hx₁ ε hε => ?_
    refine ⟨min (D.r_x - ‖x₁‖) (ε / (4 * Λ + 1)),
      lt_min (by rw [Metric.mem_ball, dist_zero_right] at hx₁; linarith) (div_pos hε (by positivity)),
      fun x₂ hx₂ hd => ?_⟩
    have h1_cl : x₁ ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_ball, dist_zero_right] at hx₁
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    have h2_cl : x₂ ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_ball, dist_zero_right] at hx₂
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    rw [Real.dist_eq]
    have hlip := D.hL_trans_lip x₂ h2_cl x₁ h1_cl
    rw [← dist_eq_norm] at hlip
    have hd2 : dist x₂ x₁ < ε / (4 * Λ + 1) := lt_of_lt_of_le hd (min_le_right _ _)
    have hm : (4 * Λ) * dist x₂ x₁ < (4 * Λ + 1) * (ε / (4 * Λ + 1)) := by
      have h1 : (4 * Λ) * dist x₂ x₁ ≤ (4 * Λ + 1) * dist x₂ x₁ :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hd2 (by positivity))
    rw [mul_div_cancel₀ _ (by positivity)] at hm; linarith
  have hex_μ_ann : ∃ μ_ann : ℝ, 0 < μ_ann ∧ μ_ann ≤ 1 / 4 ∧
      ∀ x ∈ A_ann, ∀ w : Vec3,
        |(fderiv ℝ D.L_trans x) w| ≤
          (1 - μ_ann) * Real.sqrt
            (dotProduct (fun i => w i)
              ((admSpatialBlock4 D.g_bar (mkSpacetimePt4 (D.L_trans x) x)).mulVec
                (fun i => w i))) := by
    let S_unit : Set Vec3 := Metric.sphere (0 : Vec3) 1
    have hS_comp : IsCompact S_unit := isCompact_sphere (0 : Vec3) 1
    let K_as : Set (Vec3 × Vec3) := A_ann ×ˢ S_unit
    have hKas_comp : IsCompact K_as := hA_ann_comp.prod hS_comp
    let e0_v : Vec3 := basisVec3 0
    have he0_norm : ‖e0_v‖ = 1 := by simp [e0_v, basisVec3]
    have hKas_ne : K_as.Nonempty := by
      refine ⟨((r_chi / 2) • e0_v, e0_v), ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (half_pos hr_chi_pos).le, he0_norm, mul_one]
        linarith [hr_chi_le_base2, hr_base_pos]
      · change r_chi / 2 ≤ ‖(r_chi / 2) • e0_v‖
        rw [norm_smul, Real.norm_of_nonneg (half_pos hr_chi_pos).le, he0_norm, mul_one]
      · simp [S_unit, he0_norm]
    let q_bar : Vec3 × Vec3 → ℝ := fun p =>
      dotProduct (fun i => p.2 i)
        ((admSpatialBlock4 D.g_bar (mkSpacetimePt4 (D.L_trans p.1) p.1)).mulVec (fun i => p.2 i))
    let φ_gap : Vec3 × Vec3 → ℝ := fun p =>
      1 - |(fderiv ℝ D.L_trans p.1) p.2| / Real.sqrt (q_bar p)
    have hq_bar_bounds : ∀ p ∈ K_as, (99 / 100 : ℝ) ≤ q_bar p ∧ q_bar p ≤ 101 / 100 := by
      intro ⟨x, v⟩ ⟨_, hv⟩
      have hvn : ‖v‖ = 1 := by simpa [S_unit] using hv
      let z_L := mkSpacetimePt4 (D.L_trans x) x
      have hnear_z : matL1Norm4 (D.g_bar z_L - etaMat4) ≤ 1 / 100 := by
        have hmink : minkowskiMetric4 z_L = etaMat4 := by ext α β; fin_cases α <;> fin_cases β <;> rfl
        rw [← hmink]; exact D.hg_bar_near_mink z_L
      obtain ⟨_, hwb, _⟩ := sync_near_mink_spatial_bounds (D.hg_bar_sync z_L) hnear_z
      have hb := hwb v
      rw [hvn, one_pow, mul_one, mul_one] at hb
      exact hb
    have hφ_cont : ContinuousOn φ_gap K_as := by
      have hmk_L_cont : ContinuousOn (fun x : Vec3 => mkSpacetimePt4 (D.L_trans x) x) A_ann := by
        have hL_A : ContinuousOn D.L_trans A_ann :=
          hL_cont_rx.mono (hA_ann_sub.trans Set.sdiff_subset)
        have heq : (fun x : Vec3 => mkSpacetimePt4 (D.L_trans x) x) = fun x =>
            (D.L_trans x) • basisE4 0 + ∑ j : Fin 3, (x j) • basisE4 (spatialIdx4 j) := by
          ext x ν; rw [mkSpacetimePt4_eq_basis_sum]
        rw [heq]
        exact (hL_A.smul continuousOn_const).add (continuousOn_finsetSum _ fun j _ =>
          ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.continuousOn.smul continuousOn_const))
      have hq_cont : ContinuousOn q_bar K_as := by
        dsimp only [q_bar, dotProduct, Matrix.mulVec]
        refine continuousOn_finsetSum _ fun i _ => ?_
        refine (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn).mul ?_
        refine continuousOn_finsetSum _ fun j _ => ?_
        have hg_ij : ContinuousOn
            (fun p : Vec3 × Vec3 => D.g_bar (mkSpacetimePt4 (D.L_trans p.1) p.1)
              (spatialIdx4 i) (spatialIdx4 j)) K_as :=
          (D.hg_bar_cd (spatialIdx4 i) (spatialIdx4 j)).continuous.continuousOn.comp
            (hmk_L_cont.comp continuous_fst.continuousOn fun p hp => hp.1)
            (fun _ _ => Set.mem_univ _)
        exact hg_ij.mul
          (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn)
      have hfd_cont : ContinuousOn (fun p : Vec3 × Vec3 => |(fderiv ℝ D.L_trans p.1) p.2|) K_as := by
        have hopen_off : IsOpen (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
          Metric.isOpen_ball.sdiff isClosed_singleton
        have hfd1 : ContinuousOn (fderiv ℝ D.L_trans) A_ann :=
          (((D.hL_off_tip_cd.of_le (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
            hopen_off le_rfl).mono hA_ann_sub)
        have happ : Continuous (fun q : (Vec3 →L[ℝ] ℝ) × Vec3 => q.1 q.2) :=
          isBoundedBilinearMap_apply.continuous
        exact (happ.continuousOn.comp
          ((hfd1.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
            continuous_snd.continuousOn) (fun _ _ => Set.mem_univ _)).abs
      refine continuousOn_const.sub (hfd_cont.div (Real.continuous_sqrt.comp_continuousOn hq_cont) ?_)
      intro p hp
      exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hq_bar_bounds p hp).1)).ne'
    obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hKas_comp.exists_isMinOn hKas_ne hφ_cont
    have hφ_min_pos : 0 < φ_gap p_min := by
      obtain ⟨x_m, v_m⟩ := p_min
      have hvn : ‖v_m‖ = 1 := by simpa [S_unit] using hp_min_mem.2
      have hv_ne : v_m ≠ 0 := fun h0 => by rw [h0, norm_zero] at hvn; norm_num at hvn
      have hsp := D.hL_off_tip_spacelike x_m (hA_ann_sub hp_min_mem.1) v_m hv_ne
      have hq_pos : 0 < q_bar (x_m, v_m) :=
        lt_of_lt_of_le (by norm_num) (hq_bar_bounds (x_m, v_m) hp_min_mem).1
      have hsqrt_pos : 0 < Real.sqrt (q_bar (x_m, v_m)) := Real.sqrt_pos.mpr hq_pos
      have habs_lt : |(fderiv ℝ D.L_trans x_m) v_m| < Real.sqrt (q_bar (x_m, v_m)) := by
        rw [← sq_lt_sq₀ (abs_nonneg _) hsqrt_pos.le, sq_abs, Real.sq_sqrt hq_pos.le]
        exact hsp
      have hdiv_lt : |(fderiv ℝ D.L_trans x_m) v_m| / Real.sqrt (q_bar (x_m, v_m)) < 1 :=
        (div_lt_one hsqrt_pos).mpr habs_lt
      change 0 < 1 - |(fderiv ℝ D.L_trans x_m) v_m| / Real.sqrt (q_bar (x_m, v_m))
      linarith
    let μ_ann : ℝ := min (φ_gap p_min / 2) (1 / 4)
    have hμ_pos : 0 < μ_ann := lt_min (half_pos hφ_min_pos) (by norm_num)
    refine ⟨μ_ann, hμ_pos, min_le_right _ _, fun x hx w => ?_⟩
    by_cases hw0 : w = 0
    · rw [hw0]; simp
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let v : Vec3 := ‖w‖⁻¹ • w
      have hv_S : v ∈ S_unit := by
        simp [S_unit, v, norm_smul, inv_mul_cancel₀ hwn_pos.ne']
      have hle_min : μ_ann ≤ φ_gap (x, v) :=
        le_trans (le_trans (min_le_left _ _) (half_le_self hφ_min_pos.le))
          (hp_min_le ⟨hx, hv_S⟩)
      have hq_pos : 0 < q_bar (x, v) :=
        lt_of_lt_of_le (by norm_num) (hq_bar_bounds (x, v) ⟨hx, hv_S⟩).1
      have hsqrt_pos : 0 < Real.sqrt (q_bar (x, v)) := Real.sqrt_pos.mpr hq_pos
      have hv_bd : |(fderiv ℝ D.L_trans x) v| ≤ (1 - μ_ann) * Real.sqrt (q_bar (x, v)) := by
        change μ_ann ≤ 1 - |(fderiv ℝ D.L_trans x) v| / Real.sqrt (q_bar (x, v)) at hle_min
        have h1 : |(fderiv ℝ D.L_trans x) v| / Real.sqrt (q_bar (x, v)) ≤ 1 - μ_ann := by linarith
        exact (div_le_iff₀ hsqrt_pos).mp h1
      have hw_eq : w = ‖w‖ • v := by
        change w = ‖w‖ • (‖w‖⁻¹ • w); rw [smul_smul, mul_inv_cancel₀ hwn_pos.ne', one_smul]
      have hlhs : |(fderiv ℝ D.L_trans x) w| = ‖w‖ * |(fderiv ℝ D.L_trans x) v| := by
        conv_lhs => rw [hw_eq]
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hwn_pos]
      have hrhs : Real.sqrt (q_bar (x, w)) = ‖w‖ * Real.sqrt (q_bar (x, v)) := by
        have hq_scale : q_bar (x, w) = ‖w‖ ^ 2 * q_bar (x, v) := by
          conv_lhs => rw [hw_eq]
          dsimp only [q_bar, dotProduct, Matrix.mulVec]
          simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hq_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hwn_pos.le]
      change |(fderiv ℝ D.L_trans x) w| ≤ (1 - μ_ann) * Real.sqrt (q_bar (x, w))
      rw [hlhs, hrhs]
      have hm := mul_le_mul_of_nonneg_left hv_bd hwn_pos.le
      linarith [show ‖w‖ * ((1 - μ_ann) * Real.sqrt (q_bar (x, v))) =
        (1 - μ_ann) * (‖w‖ * Real.sqrt (q_bar (x, v))) by ring, hm]
  obtain ⟨μ_ann, hμ_ann_pos, hμ_ann_le, hμ_ann_bd⟩ := hex_μ_ann
  let K₂ : ℝ := C_H + 1
  have hK2_pos : 0 < K₂ := by positivity
  let E_exp_max : ℝ := Real.exp (K₂ * (- u_base))
  have hEexp_pos : 0 < E_exp_max := Real.exp_pos _
  let b₀ : ℝ :=
    min (T.r_sync / (128 * E_exp_max))
      ((μ_ann / 2) / (E_exp_max * (C_H + 2 * B_dχ + 1)))
  have hb0_pos : 0 < b₀ :=
    lt_min (div_pos hrs_pos (by positivity))
      (div_pos (half_pos hμ_ann_pos) (by positivity))
  have hb0_exp_ann : b₀ * E_exp_max * (C_H + 2 * B_dχ + 1) ≤ μ_ann / 2 := by
    have h1 : b₀ ≤ (μ_ann / 2) / (E_exp_max * (C_H + 2 * B_dχ + 1)) := min_le_right _ _
    have hden_pos : 0 < E_exp_max * (C_H + 2 * B_dχ + 1) := by positivity
    have hm := mul_le_mul_of_nonneg_right h1 hden_pos.le
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hm
    linarith [show b₀ * (E_exp_max * (C_H + 2 * B_dχ + 1)) =
      b₀ * E_exp_max * (C_H + 2 * B_dχ + 1) by ring, hm]
  let F_top : SpacetimePt4 → ℝ := fun z =>
    z 0 - D.L_trans (spatialPart4 z) - b₀ * Real.exp (- K₂ * (z 0)) * χ (spatialPart4 z)
  have hF_top_cont : ContinuousOn F_top T.U_sync := by
    have hsp_rx : Set.MapsTo spatialPart4 T.U_sync (Metric.ball (0 : Vec3) D.r_x) := by
      intro z hz
      rw [T.hU_sync_def, Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      linarith [spatialPart4_norm_le_self z, T.hr_sync_le_rx, D.hrx_pos]
    refine ((coordCLM4 0).continuous.continuousOn.sub
      (hL_cont_rx.comp continuous_spatialPart4.continuousOn hsp_rx)).sub ?_
    exact ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (coordCLM4 0).continuous))).mul
      (hχ_cd.continuous.comp continuous_spatialPart4)).continuousOn
  let P : Set SpacetimePt4 :=
    {z : SpacetimePt4 |
      u_base < z 0 ∧
      ‖spatialPart4 z‖ < r_base - (5 / 4 : ℝ) * (z 0 - u_base) ∧
      F_top z < 0}
  have hP_u_lt : ∀ z ∈ P, z 0 < T.r_sync / 8 := by
    intro z ⟨_, hfrust, _⟩
    have h0 : 0 ≤ ‖spatialPart4 z‖ := norm_nonneg _
    have hrb : r_base = T.r_sync / 8 := rfl
    have hub : u_base = - (T.r_sync / 32) := rfl
    linarith
  have hP_sub_Khalf : P ⊆ K_half := by
    intro z hz
    have hu_lt := hP_u_lt z hz
    have hub : u_base = - (T.r_sync / 32) := rfl
    have hrb : r_base = T.r_sync / 8 := rfl
    have hu_abs : |z 0| ≤ T.r_sync / 8 := by
      rw [abs_le]; exact ⟨by linarith [hz.1], hu_lt.le⟩
    have hx_le : ‖spatialPart4 z‖ ≤ T.r_sync / 8 := by
      have := hz.2.1; linarith [hz.1]
    rw [Metric.mem_closedBall, dist_zero_right, ← mkSpacetimePt4_eta z]
    linarith [mkSpacetimePt4_norm_le_add (z 0) (spatialPart4 z)]
  have hP_sub_sync : P ⊆ T.U_sync := hP_sub_Khalf.trans hKhalf_sub
  have hP_open : IsOpen P := by
    let U₁ : Set SpacetimePt4 :=
      {z : SpacetimePt4 | u_base < z 0 ∧
        ‖spatialPart4 z‖ < r_base - (5 / 4 : ℝ) * (z 0 - u_base)}
    have hU₁_open : IsOpen U₁ :=
      (isOpen_lt continuous_const (coordCLM4 0).continuous).inter
        (isOpen_lt (continuous_norm.comp continuous_spatialPart4)
          (continuous_const.sub (continuous_const.mul ((coordCLM4 0).continuous.sub continuous_const))))
    have hF_open : IsOpen {z ∈ T.U_sync | F_top z < 0} :=
      hF_top_cont.isOpen_inter_preimage T.hU_sync_open isOpen_Iio
    have heq : P = U₁ ∩ {z ∈ T.U_sync | F_top z < 0} := by
      ext z
      exact ⟨fun hz => ⟨⟨hz.1, hz.2.1⟩, hP_sub_sync hz, hz.2.2⟩,
        fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [heq]; exact hU₁_open.inter hF_open
  have htip_mem_P : (0 : SpacetimePt4) ∈ P := by
    have hsp0 : spatialPart4 0 = 0 := by ext i; rfl
    have h00 : (0 : SpacetimePt4) 0 = 0 := rfl
    have hrb : r_base = T.r_sync / 8 := rfl
    have hub : u_base = - (T.r_sync / 32) := rfl
    refine ⟨by rw [h00]; linarith, ?_, ?_⟩
    · rw [h00, hsp0, norm_zero]; linarith
    · change (0 : SpacetimePt4) 0 - D.L_trans (spatialPart4 0) -
        b₀ * Real.exp (- K₂ * ((0 : SpacetimePt4) 0)) * χ (spatialPart4 0) < 0
      rw [h00, hsp0, D.hL_trans_zero, hχ_one 0 (by rw [norm_zero]; positivity)]
      simp [hb0_pos]
  let P_old : Set SpacetimePt4 := {z : SpacetimePt4 | z ∈ P ∧ z 0 < D.L_trans (spatialPart4 z)}
  have hP_old_open : IsOpen P_old := by
    have hL_on_P : ContinuousOn (fun z : SpacetimePt4 => z 0 - D.L_trans (spatialPart4 z)) P := by
      refine ((coordCLM4 0).continuous.continuousOn).sub
        (hL_cont_rx.comp continuous_spatialPart4.continuousOn fun z hz => ?_)
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hz.2.1, hz.1, hr_base_lt_rx]
    have heq : P_old = {z ∈ P | z 0 - D.L_trans (spatialPart4 z) < 0} := by
      ext z
      exact ⟨fun ⟨hz, hlt⟩ => ⟨hz, sub_neg.mpr hlt⟩,
        fun ⟨hz, hlt⟩ => ⟨hz, sub_neg.mp hlt⟩⟩
    rw [heq]
    exact hL_on_P.isOpen_inter_preimage hP_open isOpen_Iio
  have hP_old_sub_tip : P_old ⊆ D.U_sub_tip :=
    fun z ⟨hzP, hlt⟩ => (T.hg_sync_sub_tip z (hP_sub_sync hzP) hlt).1
  have hlow_in_P_old : ∀ z ∈ P, z 0 ≤ u_slice / 2 → z ∈ P_old := by
    intro z hzP hlow
    refine ⟨hzP, ?_⟩
    by_cases hlt_chi : ‖spatialPart4 z‖ < r_chi
    · have hx_cl : spatialPart4 z ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hlt_chi, hr_chi_le_base2, hr_base_lt_rx, D.hrx_pos]
      have h0_cl : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
        rw [Metric.mem_closedBall, dist_zero_right]; simp [D.hrx_pos.le]
      have hlip := D.hL_trans_lip (spatialPart4 z) hx_cl 0 h0_cl
      rw [D.hL_trans_zero, sub_zero, sub_zero] at hlip
      have hr_chi_bd : r_chi ≤ (- u_slice) / (32 * Λ) := min_le_right _ _
      have hL_abs : |D.L_trans (spatialPart4 z)| < (- u_slice) / 8 := by
        calc |D.L_trans (spatialPart4 z)|
            ≤ 4 * Λ * ‖spatialPart4 z‖ := hlip
          _ < 4 * Λ * r_chi := mul_lt_mul_of_pos_left hlt_chi (by positivity)
          _ ≤ 4 * Λ * ((- u_slice) / (32 * Λ)) :=
              mul_le_mul_of_nonneg_left hr_chi_bd (by positivity)
          _ = (- u_slice) / 8 := by field_simp [hΛ_pos.ne']; ring
      have hL_ge := (abs_lt.mp hL_abs).1
      linarith [hu_slice_neg]
    · have hχ0 : χ (spatialPart4 z) = 0 := hχ_zero _ (not_lt.mp hlt_chi)
      have hF : z 0 - D.L_trans (spatialPart4 z) -
          b₀ * Real.exp (- K₂ * (z 0)) * χ (spatialPart4 z) < 0 := hzP.2.2
      rw [hχ0, mul_zero, sub_zero] at hF
      linarith
  exact ⟨{
    r_base := r_base
    u_base := u_base
    u_slice := u_slice
    C_H := C_H
    r_chi := r_chi
    χ := χ
    B_dχ := B_dχ
    μ_ann := μ_ann
    K₂ := K₂
    E_exp_max := E_exp_max
    b₀ := b₀
    F_top := F_top
    P := P
    P_old := P_old
    hr_base_def := rfl
    hu_base_def := rfl
    hu_slice_def := rfl
    hr_base_pos := hr_base_pos
    hu_base_lt_slice := hu_base_lt_slice
    hu_slice_neg := hu_slice_neg
    hu_base_ge := hu_base_ge
    hr_base_lt_rx := hr_base_lt_rx
    hC_H_pos := hC_H_pos
    hK2_def := rfl
    hK2_pos := hK2_pos
    hEexp_def := rfl
    hEexp_pos := hEexp_pos
    hb0_pos := hb0_pos
    hBdχ_pos := hBdχ_pos
    hμ_ann_pos := hμ_ann_pos
    hμ_ann_le := hμ_ann_le
    hb0_exp_ann := hb0_exp_ann
    hH_quad_lip := hH_quad_lip
    hχ_cd := hχ_cd
    hχ_01 := hχ_01
    hχ_one := hχ_one
    hχ_fderiv_zero_inner := hχ_fderiv_zero_inner
    hBdχ_bd := hBdχ_bd
    hL_cont_rx := hL_cont_rx
    hμ_ann_bd := hμ_ann_bd
    hF_top_def := fun _ => rfl
    hF_top_cont := hF_top_cont
    hP_def := rfl
    hP_u_lt := hP_u_lt
    hP_sub_Khalf := hP_sub_Khalf
    hP_sub_sync := hP_sub_sync
    hP_open := hP_open
    htip_mem_P := htip_mem_P
    hP_old_def := rfl
    hP_old_open := hP_old_open
    hP_old_sub_tip := hP_old_sub_tip
    hlow_in_P_old := hlow_in_P_old
  }⟩

private lemma thickenedSyncSetup_past_barriers {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncSetup4 dev R Λ Φ W A D T) :
    (∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      S.u_base < u₁ → u₁ ≤ u₂ →
      IsSyncTimeCausalCurve4 T.g_sync T.U_sync u₁ u₂ γ →
      mkSpacetimePt4 u₂ (γ u₂) ∈ S.P →
      ∀ u ∈ Icc u₁ u₂,
        mkSpacetimePt4 u (γ u) ∈ S.P ∧
        ‖γ u‖ ≤ (S.r_base - (5 / 4 : ℝ) * (u - S.u_base)) -
          ((S.r_base - (5 / 4 : ℝ) * (u₂ - S.u_base)) - ‖γ u₂‖) ∧
        S.F_top (mkSpacetimePt4 u (γ u)) ≤
          Real.exp (- S.C_H * (u₂ - u)) * S.F_top (mkSpacetimePt4 u₂ (γ u₂))) ∧
    (∀ z ∈ S.P, ∀ u ∈ Ioc S.u_base (z 0), mkSpacetimePt4 u (spatialPart4 z) ∈ S.P) ∧
    (∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      S.u_base < u₁ → u₁ ≤ u₂ →
      IsSyncTimeCausalCurve4 T.g_sync S.P u₁ u₂ γ →
      mkSpacetimePt4 u₂ (γ u₂) ∈ S.P_old →
      ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ S.P_old) ∧
    (∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      IsSyncTimeCausalCurve4 T.g_sync S.P u₁ u₂ γ →
      mkSpacetimePt4 u₁ (γ u₁) ∈ S.P_old →
      mkSpacetimePt4 u₂ (γ u₂) ∉ S.P_old →
      ∃ u_star ∈ Ioc u₁ u₂,
        u_star = D.L_trans (γ u_star) ∧
        ∀ u ∈ Ico u₁ u_star, mkSpacetimePt4 u (γ u) ∈ S.P_old) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hrs_pos : 0 < T.r_sync := T.hr_sync_pos
  let K_half : Set SpacetimePt4 := Metric.closedBall (0 : SpacetimePt4) (T.r_sync / 2)
  have hKhalf_sub : K_half ⊆ T.U_sync := by
    rw [T.hU_sync_def]; exact Metric.closedBall_subset_ball (half_lt_self hrs_pos)
  have hKbox_in_Khalf : ∀ (u : ℝ) (x : Vec3),
      S.u_base ≤ u → u ≤ T.r_sync / 8 → ‖x‖ ≤ S.r_base →
      mkSpacetimePt4 u x ∈ K_half ∧ mkSpacetimePt4 (D.L_trans x) x ∈ K_half := by
    intro u x hu1 hu2 hx_le
    have hu_abs : |u| ≤ T.r_sync / 8 := by
      rw [abs_le]; exact ⟨by linarith [S.hu_base_def], hu2⟩
    have hz_Kh : mkSpacetimePt4 u x ∈ K_half := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [mkSpacetimePt4_norm_le_add u x, S.hr_base_def]
    have hx_rx : x ∈ Metric.ball (0 : Vec3) D.r_x := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [S.hr_base_lt_rx]
    have hL_le := L_trans_abs_le_six_fifths_norm hΛ D x hx_rx
    have hzL_Kh : mkSpacetimePt4 (D.L_trans x) x ∈ K_half := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [mkSpacetimePt4_norm_le_add (D.L_trans x) x, S.hr_base_def]
    exact ⟨hz_Kh, hzL_Kh⟩
  have hpast_P_quant : ∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      S.u_base < u₁ → u₁ ≤ u₂ →
      IsSyncTimeCausalCurve4 T.g_sync T.U_sync u₁ u₂ γ →
      mkSpacetimePt4 u₂ (γ u₂) ∈ S.P →
      ∀ u ∈ Icc u₁ u₂,
        mkSpacetimePt4 u (γ u) ∈ S.P ∧
        ‖γ u‖ ≤ (S.r_base - (5 / 4 : ℝ) * (u - S.u_base)) -
          ((S.r_base - (5 / 4 : ℝ) * (u₂ - S.u_base)) - ‖γ u₂‖) ∧
        S.F_top (mkSpacetimePt4 u (γ u)) ≤
          Real.exp (- S.C_H * (u₂ - u)) * S.F_top (mkSpacetimePt4 u₂ (γ u₂)) := by
    intro u₁ u₂ γ hu1_gt hu12 hγ hz2_P
    have hz2_P_raw : S.u_base < u₂ ∧
        ‖γ u₂‖ < S.r_base - (5 / 4 : ℝ) * (u₂ - S.u_base) ∧
        S.F_top (mkSpacetimePt4 u₂ (γ u₂)) < 0 := by
      have h := hz2_P
      rw [S.hP_def] at h
      change S.u_base < (mkSpacetimePt4 u₂ (γ u₂)) 0 ∧
        ‖spatialPart4 (mkSpacetimePt4 u₂ (γ u₂))‖ <
          S.r_base - (5 / 4 : ℝ) * ((mkSpacetimePt4 u₂ (γ u₂)) 0 - S.u_base) ∧
        S.F_top (mkSpacetimePt4 u₂ (γ u₂)) < 0 at h
      rwa [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4] at h
    have hu2_lt : u₂ < T.r_sync / 8 := by
      have := S.hP_u_lt _ hz2_P
      rwa [mkSpacetimePt4_zero] at this
    have hfrust_all : ∀ u ∈ Icc u₁ u₂,
        ‖γ u‖ ≤ (S.r_base - (5 / 4 : ℝ) * (u - S.u_base)) -
          ((S.r_base - (5 / 4 : ℝ) * (u₂ - S.u_base)) - ‖γ u₂‖) := by
      intro u hu
      have h11 := syncTimeCausalCurve4_norm_sub_le_eleven_tenths
        T.hg_sync_sync T.hg_sync_near_mink hγ hu.1 hu.2 le_rfl
      have htri : ‖γ u‖ ≤ ‖γ u₂‖ + ‖γ u₂ - γ u‖ := by
        calc ‖γ u‖ = ‖γ u₂ - (γ u₂ - γ u)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith [hu.2]
    have hx_le_rbase : ∀ u ∈ Icc u₁ u₂, ‖γ u‖ ≤ S.r_base := by
      intro u hu
      linarith [hfrust_all u hu, hz2_P_raw.2.1, hu1_gt, hu.1]
    have hγ_rx : ∀ u ∈ Icc u₁ u₂, γ u ∈ Metric.ball (0 : Vec3) D.r_x := by
      intro u hu
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hx_le_rbase u hu, S.hr_base_lt_rx]
    let f_top : ℝ → ℝ := fun u => S.F_top (mkSpacetimePt4 u (γ u))
    have hftop_eq : ∀ s : ℝ,
        f_top s = s - D.L_trans (γ s) - S.b₀ * Real.exp (- S.K₂ * s) * S.χ (γ s) := by
      intro s
      change S.F_top (mkSpacetimePt4 s (γ s)) = _
      rw [S.hF_top_def, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
    obtain ⟨C_ftop, hftop_lip⟩ : ∃ C_ftop : NNReal, LipschitzOnWith C_ftop f_top (Icc u₁ u₂) := by
      let C_num : ℝ := 1 + 8 * Λ + S.b₀ * S.E_exp_max * (S.K₂ + 2 * S.B_dχ)
      have hC_nn : 0 ≤ C_num := by
        have := S.hb0_pos; have := S.hEexp_pos; have := S.hK2_pos; have := S.hBdχ_pos
        positivity
      let C_nn : NNReal := ⟨C_num, hC_nn⟩
      refine ⟨C_nn, LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_⟩
      change dist (f_top r₁) (f_top r₂) ≤ C_num * dist r₁ r₂
      rw [Real.dist_eq, Real.dist_eq]
      have hγ_d : ‖γ r₁ - γ r₂‖ ≤ 2 * |r₁ - r₂| := by
        have h1 := hγ.lipschitz.dist_le_mul r₁ hr₁ r₂ hr₂
        rwa [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat] at h1
      have hL_d : |D.L_trans (γ r₁) - D.L_trans (γ r₂)| ≤ 8 * Λ * |r₁ - r₂| := by
        have h1_cl : γ r₁ ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
          have hb := hγ_rx r₁ hr₁; rw [Metric.mem_ball, dist_zero_right] at hb
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
        have h2_cl : γ r₂ ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
          have hb := hγ_rx r₂ hr₂; rw [Metric.mem_ball, dist_zero_right] at hb
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
        exact le_trans (D.hL_trans_lip _ h1_cl _ h2_cl) (by nlinarith [hγ_d, hΛ_pos])
      have hexp_le : ∀ r ∈ Icc u₁ u₂, Real.exp (- S.K₂ * r) ≤ S.E_exp_max := fun r hr => by
        rw [S.hEexp_def]
        exact Real.exp_le_exp.mpr (by nlinarith [hu1_gt, hr.1, S.hK2_pos])
      have hexp_d : |Real.exp (- S.K₂ * r₁) - Real.exp (- S.K₂ * r₂)| ≤ S.E_exp_max * S.K₂ * |r₁ - r₂| := by
        let g_e : ℝ → ℝ := fun s => Real.exp (- S.K₂ * s)
        have hm := (convex_Icc u₁ u₂).norm_image_sub_le_of_norm_deriv_le (f := g_e)
          (fun r _ => (hasDerivAt_exp_const_mul (- S.K₂) r).differentiableAt)
          (fun r hr => by
            rw [(hasDerivAt_exp_const_mul (- S.K₂) r).deriv, Real.norm_eq_abs, abs_mul, abs_neg,
              abs_of_pos S.hK2_pos, abs_of_pos (Real.exp_pos _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hexp_le r hr) S.hK2_pos.le)
          hr₂ hr₁
        simpa [g_e, Real.norm_eq_abs, mul_assoc] using hm
      have hχ_d : |S.χ (γ r₁) - S.χ (γ r₂)| ≤ 2 * S.B_dχ * |r₁ - r₂| := by
        have h1_cb : γ r₁ ∈ Metric.closedBall (0 : Vec3) S.r_base := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hx_le_rbase r₁ hr₁
        have h2_cb : γ r₂ ∈ Metric.closedBall (0 : Vec3) S.r_base := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hx_le_rbase r₂ hr₂
        have hm := (convex_closedBall (0 : Vec3) S.r_base).norm_image_sub_le_of_norm_fderiv_le
          (fun x _ => (S.hχ_cd.differentiable (by simp)) x)
          (fun x hx => S.hBdχ_bd x hx) h2_cb h1_cb
        rw [Real.norm_eq_abs] at hm
        nlinarith [hm, hγ_d, S.hBdχ_pos]
      have hsplit : f_top r₁ - f_top r₂ =
          (r₁ - r₂) - (D.L_trans (γ r₁) - D.L_trans (γ r₂)) -
          S.b₀ * ((Real.exp (- S.K₂ * r₁) - Real.exp (- S.K₂ * r₂)) * S.χ (γ r₁) +
            Real.exp (- S.K₂ * r₂) * (S.χ (γ r₁) - S.χ (γ r₂))) := by
        rw [hftop_eq r₁, hftop_eq r₂]; ring
      rw [hsplit]
      have ha1 := abs_sub (r₁ - r₂) (D.L_trans (γ r₁) - D.L_trans (γ r₂))
      have hprod_bd : |(Real.exp (- S.K₂ * r₁) - Real.exp (- S.K₂ * r₂)) * S.χ (γ r₁) +
          Real.exp (- S.K₂ * r₂) * (S.χ (γ r₁) - S.χ (γ r₂))| ≤
          S.E_exp_max * (S.K₂ + 2 * S.B_dχ) * |r₁ - r₂| := by
        have htr := abs_add_le ((Real.exp (- S.K₂ * r₁) - Real.exp (- S.K₂ * r₂)) * S.χ (γ r₁))
          (Real.exp (- S.K₂ * r₂) * (S.χ (γ r₁) - S.χ (γ r₂)))
        rw [abs_mul, abs_mul, abs_of_nonneg (S.hχ_01 (γ r₁)).1, abs_of_pos (Real.exp_pos _)] at htr
        have hm1 : |Real.exp (- S.K₂ * r₁) - Real.exp (- S.K₂ * r₂)| * S.χ (γ r₁) ≤
            (S.E_exp_max * S.K₂ * |r₁ - r₂|) * 1 :=
          mul_le_mul hexp_d (S.hχ_01 (γ r₁)).2 (S.hχ_01 (γ r₁)).1
            (mul_nonneg (mul_nonneg S.hEexp_pos.le S.hK2_pos.le) (abs_nonneg _))
        have hm2 : Real.exp (- S.K₂ * r₂) * |S.χ (γ r₁) - S.χ (γ r₂)| ≤
            S.E_exp_max * (2 * S.B_dχ * |r₁ - r₂|) :=
          mul_le_mul (hexp_le r₂ hr₂) hχ_d (abs_nonneg _) S.hEexp_pos.le
        nlinarith
      have hsub1 := abs_sub ((r₁ - r₂) - (D.L_trans (γ r₁) - D.L_trans (γ r₂)))
        (S.b₀ * ((Real.exp (- S.K₂ * r₁) - Real.exp (- S.K₂ * r₂)) * S.χ (γ r₁) +
          Real.exp (- S.K₂ * r₂) * (S.χ (γ r₁) - S.χ (γ r₂))))
      rw [abs_mul, abs_of_pos S.hb0_pos] at hsub1
      have hm_b0 := mul_le_mul_of_nonneg_left hprod_bd S.hb0_pos.le
      have hC_expand : C_num * |r₁ - r₂| =
          |r₁ - r₂| + 8 * Λ * |r₁ - r₂| + S.b₀ * (S.E_exp_max * (S.K₂ + 2 * S.B_dχ) * |r₁ - r₂|) := by
        dsimp only [C_num]; ring
      linarith
    have hftop_deriv_ae : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁ u₂ → - S.C_H * |f_top u| ≤ deriv f_top u := by
      have hae_L := ae_hasDerivAt_L_trans_comp_spatial hΛ D hu12 hγ.lipschitz hγ_rx
      filter_upwards [hae_L, hγ.ae_spatial_speed] with u hLu hsp_u hu_ioo
      obtain ⟨hd_γ, hL_cases⟩ := hLu hu_ioo
      let v : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => deriv (fun r => γ r i) u)
      have hv_norm_le2 : ‖v‖ ≤ 2 := by
        have hzu_U : mkSpacetimePt4 u (γ u) ∈ T.U_sync :=
          hγ.maps_to u (Ioo_subset_Icc_self hu_ioo)
        obtain ⟨_, hwb, _⟩ := sync_near_mink_spatial_bounds
          (T.hg_sync_sync _ hzu_U) (T.hg_sync_near_mink _ hzu_U)
        have h1 := le_trans (hwb v).1 (hsp_u hu_ioo)
        have hsq : ‖v‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by nlinarith
        exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
      have hv_sq_le4 : ∑ i : Fin 3, (v i) ^ 2 ≤ 4 := by
        have h1 : ‖v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        rw [← h1]; nlinarith [norm_nonneg v]
      have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (- S.K₂ * s))
          (- S.K₂ * Real.exp (- S.K₂ * u)) u :=
        hasDerivAt_exp_const_mul (- S.K₂) u
      have hd_χ : HasDerivAt (fun s : ℝ => S.χ (γ s)) ((fderiv ℝ S.χ (γ u)) v) u :=
        ((S.hχ_cd.differentiable (by simp)) (γ u)).hasFDerivAt.comp_hasDerivAt u hd_γ
      have hd_bump : HasDerivAt (fun s : ℝ => S.b₀ * Real.exp (- S.K₂ * s) * S.χ (γ s))
          (S.b₀ * ((- S.K₂ * Real.exp (- S.K₂ * u)) * S.χ (γ u) +
            Real.exp (- S.K₂ * u) * ((fderiv ℝ S.χ (γ u)) v))) u := by
        have h1 := (hd_exp.mul hd_χ).const_mul S.b₀
        simpa [mul_assoc, mul_add] using h1
      obtain ⟨hz_Kh, hzL_Kh⟩ := hKbox_in_Khalf u (γ u)
        (le_trans hu1_gt.le hu_ioo.1.le) (le_trans hu_ioo.2.le hu2_lt.le)
        (hx_le_rbase u (Ioo_subset_Icc_self hu_ioo))
      have hexp_le_max : Real.exp (- S.K₂ * u) ≤ S.E_exp_max := by
        rw [S.hEexp_def]
        exact Real.exp_le_exp.mpr (by nlinarith [hu1_gt, hu_ioo.1, S.hK2_pos])
      have hu_sub_L : |u - D.L_trans (γ u)| ≤ |f_top u| + S.b₀ * Real.exp (- S.K₂ * u) := by
        have hrew : u - D.L_trans (γ u) = f_top u + S.b₀ * Real.exp (- S.K₂ * u) * S.χ (γ u) := by
          rw [hftop_eq u]; ring
        rw [hrew]
        have htr := abs_add_le (f_top u) (S.b₀ * Real.exp (- S.K₂ * u) * S.χ (γ u))
        have h2 : |S.b₀ * Real.exp (- S.K₂ * u) * S.χ (γ u)| ≤ S.b₀ * Real.exp (- S.K₂ * u) := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg S.hb0_pos.le (Real.exp_pos _).le) (S.hχ_01 (γ u)).1)]
          exact mul_le_of_le_one_right (mul_nonneg S.hb0_pos.le (Real.exp_pos _).le) (S.hχ_01 (γ u)).2
        linarith
      have hzbar_eq : D.g_bar (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) =
          T.g_sync (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) :=
        (T.hg_sync_eq_gbar _ (hKhalf_sub hzL_Kh)
          (by rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4])).symm
      have hsqrt_qbar : Real.sqrt (dotProduct (fun i => v i)
          ((admSpatialBlock4 D.g_bar (mkSpacetimePt4 (D.L_trans (γ u)) (γ u))).mulVec (fun i => v i))) ≤
          1 + S.C_H * |f_top u| + S.C_H * S.b₀ * Real.exp (- S.K₂ * u) := by
        have h1 : admSpatialBlock4 D.g_bar (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) =
            admSpatialBlock4 T.g_sync (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) := by
          ext i j; dsimp only [admSpatialBlock4]; simp [hzbar_eq]
        rw [h1]
        have hdiff_H := S.hH_quad_lip (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) hzL_Kh
          (mkSpacetimePt4 u (γ u)) hz_Kh (fun i => v i) hv_sq_le4
        have hnorm_zdiff : ‖mkSpacetimePt4 (D.L_trans (γ u)) (γ u) - mkSpacetimePt4 u (γ u)‖ ≤
            |u - D.L_trans (γ u)| := by
          have h := mkSpacetimePt4_sub_norm_le_add (D.L_trans (γ u)) u (γ u) (γ u)
          rw [sub_self, norm_zero, add_zero, abs_sub_comm] at h
          exact h
        have hsp_v : dotProduct (fun i => v i)
            ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 u (γ u))).mulVec (fun i => v i)) ≤ 1 :=
          hsp_u hu_ioo
        have hlin : dotProduct (fun i => v i)
            ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 (D.L_trans (γ u)) (γ u))).mulVec (fun i => v i)) ≤
            1 + (S.C_H * |f_top u| + S.C_H * S.b₀ * Real.exp (- S.K₂ * u)) := by
          have hm1 := mul_le_mul_of_nonneg_left hnorm_zdiff S.hC_H_pos.le
          have hm2 := mul_le_mul_of_nonneg_left hu_sub_L S.hC_H_pos.le
          linarith [(abs_le.mp hdiff_H).2]
        have hnn_y : 0 ≤ S.C_H * |f_top u| + S.C_H * S.b₀ * Real.exp (- S.K₂ * u) := by
          have := S.hC_H_pos; have := S.hb0_pos; positivity
        have hsq : dotProduct (fun i => v i)
            ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 (D.L_trans (γ u)) (γ u))).mulVec (fun i => v i)) ≤
            (1 + S.C_H * |f_top u| + S.C_H * S.b₀ * Real.exp (- S.K₂ * u)) ^ 2 := by
          nlinarith [sq_nonneg (S.C_H * |f_top u| + S.C_H * S.b₀ * Real.exp (- S.K₂ * u))]
        exact (Real.sqrt_le_left (by linarith)).mpr hsq
      have hftop_fun : f_top = fun s =>
          s - D.L_trans (γ s) - S.b₀ * Real.exp (- S.K₂ * s) * S.χ (γ s) :=
        funext hftop_eq
      rcases hL_cases with ⟨hγ_ne0, hd_L⟩ | ⟨hγ_eq0, hv0, hd_L⟩
      · have hd_f : HasDerivAt f_top
            (1 - (fderiv ℝ D.L_trans (γ u)) v -
              S.b₀ * ((- S.K₂ * Real.exp (- S.K₂ * u)) * S.χ (γ u) +
                Real.exp (- S.K₂ * u) * ((fderiv ℝ S.χ (γ u)) v))) u := by
          rw [hftop_fun]
          exact ((hasDerivAt_id u).sub hd_L).sub hd_bump
        rw [hd_f.deriv]
        by_cases hinner : ‖γ u‖ ≤ S.r_chi / 2
        · rw [S.hχ_one (γ u) hinner, S.hχ_fderiv_zero_inner (γ u) hinner]
          simp only [_root_.zero_apply, mul_zero, add_zero, mul_one]
          have hdL_bd : |(fderiv ℝ D.L_trans (γ u)) v| ≤
              1 + S.C_H * |f_top u| + S.C_H * S.b₀ * Real.exp (- S.K₂ * u) := by
            by_cases hv_zero : v = 0
            · rw [hv_zero, map_zero, abs_zero]
              have := S.hC_H_pos; have := S.hb0_pos; positivity
            · have hsp_L := D.hL_off_tip_spacelike (γ u)
                ⟨hγ_rx u (Ioo_subset_Icc_self hu_ioo), hγ_ne0⟩ v hv_zero
              exact le_trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsp_L.le) hsqrt_qbar
          have hdL_le := (abs_le.mp hdL_bd).2
          rw [S.hK2_def] at hdL_le ⊢
          nlinarith [S.hb0_pos, Real.exp_pos (- (S.C_H + 1) * u)]
        · have h_ann : γ u ∈ Metric.closedBall (0 : Vec3) S.r_base ∩
              {x : Vec3 | S.r_chi / 2 ≤ ‖x‖} := by
            refine ⟨?_, le_of_not_ge hinner⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hx_le_rbase u (Ioo_subset_Icc_self hu_ioo)
          have hdL_ann := S.hμ_ann_bd (γ u) h_ann v
          have h1m_pos : 0 ≤ 1 - S.μ_ann := by linarith [S.hμ_ann_le]
          have hdL_bd : |(fderiv ℝ D.L_trans (γ u)) v| ≤
              (1 - S.μ_ann) + S.C_H * |f_top u| + S.C_H * S.b₀ * Real.exp (- S.K₂ * u) := by
            have hm := mul_le_mul_of_nonneg_left hsqrt_qbar h1m_pos
            have hsub : (1 - S.μ_ann) * (S.C_H * |f_top u| + S.C_H * S.b₀ * Real.exp (- S.K₂ * u)) ≤
                S.C_H * |f_top u| + S.C_H * S.b₀ * Real.exp (- S.K₂ * u) :=
              mul_le_of_le_one_left
                (by have := S.hC_H_pos; have := S.hb0_pos; positivity)
                (by linarith [S.hμ_ann_pos])
            linarith [le_trans hdL_ann hm]
          have hdχ_bd : |(fderiv ℝ S.χ (γ u)) v| ≤ 2 * S.B_dχ := by
            calc |(fderiv ℝ S.χ (γ u)) v|
                = ‖(fderiv ℝ S.χ (γ u)) v‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ S.χ (γ u)‖ * ‖v‖ := (fderiv ℝ S.χ (γ u)).le_opNorm v
              _ ≤ S.B_dχ * 2 := mul_le_mul (S.hBdχ_bd (γ u) h_ann.1) hv_norm_le2 (norm_nonneg _) S.hBdχ_pos.le
              _ = 2 * S.B_dχ := by ring
          have hK_term_nn : 0 ≤ S.b₀ * S.K₂ * Real.exp (- S.K₂ * u) * S.χ (γ u) :=
            mul_nonneg (mul_nonneg (mul_nonneg S.hb0_pos.le S.hK2_pos.le) (Real.exp_pos _).le)
              (S.hχ_01 (γ u)).1
          have hb_err : S.b₀ * Real.exp (- S.K₂ * u) * (S.C_H + 2 * S.B_dχ) ≤ S.μ_ann / 2 := by
            have hm1 := mul_le_mul_of_nonneg_left hexp_le_max S.hb0_pos.le
            have hfac_nn : 0 ≤ S.C_H + 2 * S.B_dχ := by
              have := S.hC_H_pos; have := S.hBdχ_pos; positivity
            have hm2 := mul_le_mul_of_nonneg_right hm1 hfac_nn
            have hm3 : S.b₀ * S.E_exp_max * (S.C_H + 2 * S.B_dχ) ≤
                S.b₀ * S.E_exp_max * (S.C_H + 2 * S.B_dχ + 1) := by
              have hbe_nn : 0 ≤ S.b₀ * S.E_exp_max := mul_nonneg S.hb0_pos.le S.hEexp_pos.le
              linarith
            exact le_trans hm2 (le_trans hm3 S.hb0_exp_ann)
          have hdL_hi := (abs_le.mp hdL_bd).2
          have hdχ_hi := (abs_le.mp hdχ_bd).2
          have hexp_pos : 0 < S.b₀ * Real.exp (- S.K₂ * u) := mul_pos S.hb0_pos (Real.exp_pos _)
          have hχ_term : S.b₀ * (Real.exp (- S.K₂ * u) * (fderiv ℝ S.χ (γ u)) v) ≤
              S.b₀ * Real.exp (- S.K₂ * u) * (2 * S.B_dχ) := by
            nlinarith [hexp_pos, hdχ_hi]
          linarith [S.hμ_ann_pos]
      · change v = 0 at hv0
        have hd_f : HasDerivAt f_top
            (1 - 0 - S.b₀ * ((- S.K₂ * Real.exp (- S.K₂ * u)) * S.χ (γ u) +
              Real.exp (- S.K₂ * u) * ((fderiv ℝ S.χ (γ u)) v))) u := by
          rw [hftop_fun]
          exact ((hasDerivAt_id u).sub hd_L).sub hd_bump
        rw [hd_f.deriv, hv0, map_zero, mul_zero, add_zero]
        have hK_nn : 0 ≤ S.b₀ * S.K₂ * Real.exp (- S.K₂ * u) * S.χ (γ u) :=
          mul_nonneg (mul_nonneg (mul_nonneg S.hb0_pos.le S.hK2_pos.le) (Real.exp_pos _).le)
            (S.hχ_01 (γ u)).1
        have hCH_nn : 0 ≤ S.C_H * |f_top u| := mul_nonneg S.hC_H_pos.le (abs_nonneg _)
        linarith
    have hftop_quant := differential_barrier_neg_1d S.hC_H_pos hu12 hftop_lip hz2_P_raw.2.2 hftop_deriv_ae
    intro u hu
    have hf_le := hftop_quant u hu
    have hfr_le := hfrust_all u hu
    refine ⟨?_, hfr_le, hf_le⟩
    rw [S.hP_def]
    change S.u_base < (mkSpacetimePt4 u (γ u)) 0 ∧
      ‖spatialPart4 (mkSpacetimePt4 u (γ u))‖ <
        S.r_base - (5 / 4 : ℝ) * ((mkSpacetimePt4 u (γ u)) 0 - S.u_base) ∧
      S.F_top (mkSpacetimePt4 u (γ u)) < 0
    rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
    exact ⟨lt_of_lt_of_le hu1_gt hu.1,
      by linarith [hz2_P_raw.2.1],
      lt_of_le_of_lt hf_le (mul_neg_of_pos_of_neg (Real.exp_pos _) hz2_P_raw.2.2)⟩
  have hvert_down_P : ∀ z ∈ S.P, ∀ u ∈ Ioc S.u_base (z 0), mkSpacetimePt4 u (spatialPart4 z) ∈ S.P := by
    intro z hz u ⟨hu_gt, hu_le⟩
    have hz_raw : S.u_base < z 0 ∧
        ‖spatialPart4 z‖ < S.r_base - (5 / 4 : ℝ) * (z 0 - S.u_base) ∧
        S.F_top z < 0 := by rwa [S.hP_def] at hz
    let γ_c : ℝ → Vec3 := fun _ => spatialPart4 z
    have hγ_c : IsSyncTimeCausalCurve4 T.g_sync T.U_sync u (z 0) γ_c := by
      refine ⟨hu_le, fun s hs => ?_, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp [γ_c], ?_⟩
      · rw [T.hU_sync_def, Metric.mem_ball, dist_zero_right]
        have hs_abs : |s| ≤ T.r_sync / 8 := by
          rw [abs_le]
          exact ⟨by linarith [S.hu_base_def, hu_gt, hs.1], le_trans hs.2 (S.hP_u_lt z hz).le⟩
        have hx_le : ‖spatialPart4 z‖ < S.r_base := by linarith [hz_raw.2.1, hz_raw.1]
        linarith [mkSpacetimePt4_norm_le_add s (spatialPart4 z), S.hr_base_def]
      · refine Eventually.of_forall fun s _ => ?_
        have h0 : (fun i : Fin 3 => deriv (fun _ : ℝ => spatialPart4 z i) s) = 0 := by ext i; simp
        change dotProduct (fun i : Fin 3 => deriv (fun _ : ℝ => spatialPart4 z i) s) _ ≤ 1
        rw [h0, zero_dotProduct]; norm_num
    have hz_eq : mkSpacetimePt4 (z 0) (γ_c (z 0)) = z := mkSpacetimePt4_eta z
    exact (hpast_P_quant hu_gt hu_le hγ_c (hz_eq ▸ hz) u ⟨le_rfl, hu_le⟩).1
  have hpast_P_old : ∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      S.u_base < u₁ → u₁ ≤ u₂ →
      IsSyncTimeCausalCurve4 T.g_sync S.P u₁ u₂ γ →
      mkSpacetimePt4 u₂ (γ u₂) ∈ S.P_old →
      ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ S.P_old := by
    intro u₁ u₂ γ hu1_gt hu12 hγ hz2_old
    let f_old : ℝ → ℝ := fun u => u - D.L_trans (γ u)
    have hγ_rbase : ∀ u ∈ Icc u₁ u₂, ‖γ u‖ < S.r_base := by
      intro u hu
      have hz_P := hγ.maps_to u hu
      rw [S.hP_def] at hz_P
      change S.u_base < (mkSpacetimePt4 u (γ u)) 0 ∧
        ‖spatialPart4 (mkSpacetimePt4 u (γ u))‖ <
          S.r_base - (5 / 4 : ℝ) * ((mkSpacetimePt4 u (γ u)) 0 - S.u_base) ∧ _ at hz_P
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4] at hz_P
      linarith [hz_P.1, hz_P.2.1]
    have hγ_rx : ∀ u ∈ Icc u₁ u₂, γ u ∈ Metric.ball (0 : Vec3) D.r_x := by
      intro u hu
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hγ_rbase u hu, S.hr_base_lt_rx]
    obtain ⟨C_fold, hfold_lip⟩ : ∃ C_fold : NNReal, LipschitzOnWith C_fold f_old (Icc u₁ u₂) := by
      let C_num : ℝ := 1 + 8 * Λ
      have hC_nn : 0 ≤ C_num := by positivity
      let C_nn : NNReal := ⟨C_num, hC_nn⟩
      refine ⟨C_nn, LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_⟩
      change dist (f_old r₁) (f_old r₂) ≤ C_num * dist r₁ r₂
      rw [Real.dist_eq, Real.dist_eq]
      have hγ_d : ‖γ r₁ - γ r₂‖ ≤ 2 * |r₁ - r₂| := by
        have h1 := hγ.lipschitz.dist_le_mul r₁ hr₁ r₂ hr₂
        rwa [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat] at h1
      have h1_cl : γ r₁ ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
        have hb := hγ_rx r₁ hr₁; rw [Metric.mem_ball, dist_zero_right] at hb
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
      have h2_cl : γ r₂ ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
        have hb := hγ_rx r₂ hr₂; rw [Metric.mem_ball, dist_zero_right] at hb
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
      have hL_d := D.hL_trans_lip _ h1_cl _ h2_cl
      have hsplit : f_old r₁ - f_old r₂ = (r₁ - r₂) - (D.L_trans (γ r₁) - D.L_trans (γ r₂)) := by
        dsimp only [f_old]; ring
      rw [hsplit]
      have ha := abs_sub (r₁ - r₂) (D.L_trans (γ r₁) - D.L_trans (γ r₂))
      have hC_exp : C_num * |r₁ - r₂| = |r₁ - r₂| + 8 * Λ * |r₁ - r₂| := by dsimp only [C_num]; ring
      nlinarith [hL_d, hγ_d, hΛ_pos]
    have hfold_deriv_ae : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁ u₂ → - S.C_H * |f_old u| ≤ deriv f_old u := by
      have hae_L := ae_hasDerivAt_L_trans_comp_spatial hΛ D hu12 hγ.lipschitz hγ_rx
      filter_upwards [hae_L, hγ.ae_spatial_speed] with u hLu hsp_u hu_ioo
      obtain ⟨_, hL_cases⟩ := hLu hu_ioo
      let v : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => deriv (fun r => γ r i) u)
      have hz_P : mkSpacetimePt4 u (γ u) ∈ S.P := hγ.maps_to u (Ioo_subset_Icc_self hu_ioo)
      have hv_sq_le4 : ∑ i : Fin 3, (v i) ^ 2 ≤ 4 := by
        obtain ⟨_, hwb, _⟩ := sync_near_mink_spatial_bounds
          (T.hg_sync_sync _ (S.hP_sub_sync hz_P)) (T.hg_sync_near_mink _ (S.hP_sub_sync hz_P))
        have h1 := le_trans (hwb v).1 (hsp_u hu_ioo)
        have h2 : ‖v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        rw [h2] at h1; linarith
      have hu_lt_r8 : u < T.r_sync / 8 := by
        have := S.hP_u_lt _ hz_P; rwa [mkSpacetimePt4_zero] at this
      obtain ⟨hz_Kh, hzL_Kh⟩ := hKbox_in_Khalf u (γ u)
        (le_trans hu1_gt.le hu_ioo.1.le) hu_lt_r8.le
        (hγ_rbase u (Ioo_subset_Icc_self hu_ioo)).le
      have hzbar_eq : D.g_bar (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) =
          T.g_sync (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) :=
        (T.hg_sync_eq_gbar _ (hKhalf_sub hzL_Kh)
          (by rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4])).symm
      have hsqrt_qbar : Real.sqrt (dotProduct (fun i => v i)
          ((admSpatialBlock4 D.g_bar (mkSpacetimePt4 (D.L_trans (γ u)) (γ u))).mulVec (fun i => v i))) ≤
          1 + S.C_H * |f_old u| := by
        have h1 : admSpatialBlock4 D.g_bar (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) =
            admSpatialBlock4 T.g_sync (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) := by
          ext i j; dsimp only [admSpatialBlock4]; simp [hzbar_eq]
        rw [h1]
        have hdiff_H := S.hH_quad_lip (mkSpacetimePt4 (D.L_trans (γ u)) (γ u)) hzL_Kh
          (mkSpacetimePt4 u (γ u)) hz_Kh (fun i => v i) hv_sq_le4
        have hnorm_zdiff : ‖mkSpacetimePt4 (D.L_trans (γ u)) (γ u) - mkSpacetimePt4 u (γ u)‖ ≤
            |f_old u| := by
          have h := mkSpacetimePt4_sub_norm_le_add (D.L_trans (γ u)) u (γ u) (γ u)
          rw [sub_self, norm_zero, add_zero, abs_sub_comm] at h
          exact h
        have hsp_v : dotProduct (fun i => v i)
            ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 u (γ u))).mulVec (fun i => v i)) ≤ 1 :=
          hsp_u hu_ioo
        have hlin : dotProduct (fun i => v i)
            ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 (D.L_trans (γ u)) (γ u))).mulVec (fun i => v i)) ≤
            1 + S.C_H * |f_old u| := by
          have hm := mul_le_mul_of_nonneg_left hnorm_zdiff S.hC_H_pos.le
          linarith [(abs_le.mp hdiff_H).2]
        have hnn : 0 ≤ S.C_H * |f_old u| := mul_nonneg S.hC_H_pos.le (abs_nonneg _)
        have hsq : dotProduct (fun i => v i)
            ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 (D.L_trans (γ u)) (γ u))).mulVec (fun i => v i)) ≤
            (1 + S.C_H * |f_old u|) ^ 2 := by
          nlinarith [sq_nonneg (S.C_H * |f_old u|)]
        exact (Real.sqrt_le_left (by linarith)).mpr hsq
      rcases hL_cases with ⟨hγ_ne0, hd_L⟩ | ⟨_, _, hd_L⟩
      · have hd_f : HasDerivAt f_old (1 - (fderiv ℝ D.L_trans (γ u)) v) u :=
          (hasDerivAt_id u).sub hd_L
        rw [hd_f.deriv]
        by_cases hv_zero : v = 0
        · rw [hv_zero, map_zero, sub_zero]
          linarith [mul_nonneg S.hC_H_pos.le (abs_nonneg (f_old u))]
        · have hsp_L := D.hL_off_tip_spacelike (γ u)
            ⟨hγ_rx u (Ioo_subset_Icc_self hu_ioo), hγ_ne0⟩ v hv_zero
          have hdL_le : |(fderiv ℝ D.L_trans (γ u)) v| ≤ 1 + S.C_H * |f_old u| :=
            le_trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsp_L.le) hsqrt_qbar
          linarith [(abs_le.mp hdL_le).2]
      · have hd_f : HasDerivAt f_old (1 - 0) u := (hasDerivAt_id u).sub hd_L
        rw [hd_f.deriv]
        linarith [mul_nonneg S.hC_H_pos.le (abs_nonneg (f_old u))]
    have hf2_neg : f_old u₂ < 0 := by
      have h1 := hz2_old
      rw [S.hP_old_def] at h1
      have h2 : (mkSpacetimePt4 u₂ (γ u₂)) 0 < D.L_trans (spatialPart4 (mkSpacetimePt4 u₂ (γ u₂))) := h1.2
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4] at h2
      change u₂ - D.L_trans (γ u₂) < 0; linarith
    have hquant := differential_barrier_neg_1d S.hC_H_pos hu12 hfold_lip hf2_neg hfold_deriv_ae
    intro u hu
    rw [S.hP_old_def]
    refine ⟨hγ.maps_to u hu, ?_⟩
    rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
    have hneg : f_old u < 0 := lt_of_le_of_lt (hquant u hu)
      (mul_neg_of_pos_of_neg (Real.exp_pos _) hf2_neg)
    change u - D.L_trans (γ u) < 0 at hneg
    linarith
  have hgraph_exit_on_causal : ∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      IsSyncTimeCausalCurve4 T.g_sync S.P u₁ u₂ γ →
      mkSpacetimePt4 u₁ (γ u₁) ∈ S.P_old →
      mkSpacetimePt4 u₂ (γ u₂) ∉ S.P_old →
      ∃ u_star ∈ Ioc u₁ u₂,
        u_star = D.L_trans (γ u_star) ∧
        ∀ u ∈ Ico u₁ u_star, mkSpacetimePt4 u (γ u) ∈ S.P_old := by
    intro u₁ u₂ γ hγ hz1_old hz2_not
    let f_old : ℝ → ℝ := fun u => u - D.L_trans (γ u)
    have hf_cont : ContinuousOn f_old (Icc u₁ u₂) := by
      refine continuousOn_id.sub (S.hL_cont_rx.comp hγ.lipschitz.continuousOn fun u hu => ?_)
      have hz_P := hγ.maps_to u hu
      rw [S.hP_def] at hz_P
      change S.u_base < (mkSpacetimePt4 u (γ u)) 0 ∧
        ‖spatialPart4 (mkSpacetimePt4 u (γ u))‖ <
          S.r_base - (5 / 4 : ℝ) * ((mkSpacetimePt4 u (γ u)) 0 - S.u_base) ∧ _ at hz_P
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4] at hz_P
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hz_P.1, hz_P.2.1, S.hr_base_lt_rx]
    have hf1_neg : f_old u₁ < 0 := by
      have h1 := hz1_old; rw [S.hP_old_def] at h1
      have h2 : (mkSpacetimePt4 u₁ (γ u₁)) 0 < D.L_trans (spatialPart4 (mkSpacetimePt4 u₁ (γ u₁))) := h1.2
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4] at h2
      change u₁ - D.L_trans (γ u₁) < 0; linarith
    have hf2_nn : 0 ≤ f_old u₂ := by
      by_contra hlt
      apply hz2_not
      rw [S.hP_old_def]
      refine ⟨hγ.maps_to u₂ ⟨hγ.le_u, le_rfl⟩, ?_⟩
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      change ¬ 0 ≤ u₂ - D.L_trans (γ u₂) at hlt
      linarith
    let S_nn : Set ℝ := {u ∈ Icc u₁ u₂ | 0 ≤ f_old u}
    have hS_ne : S_nn.Nonempty := ⟨u₂, ⟨hγ.le_u, le_rfl⟩, hf2_nn⟩
    have hS_bdd : BddBelow S_nn := ⟨u₁, fun u hu => hu.1.1⟩
    have hS_closed : IsClosed S_nn :=
      hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let u_star : ℝ := sInf S_nn
    have hustar_mem : u_star ∈ S_nn := hS_closed.csInf_mem hS_ne hS_bdd
    have hustar_gt : u₁ < u_star :=
      lt_of_le_of_ne hustar_mem.1.1 fun heq => by linarith [heq ▸ hf1_neg, hustar_mem.2]
    have hlt_before : ∀ u ∈ Ico u₁ u_star, f_old u < 0 := by
      intro u hu
      by_contra hnn
      have hle : u_star ≤ u := csInf_le hS_bdd ⟨⟨hu.1, le_trans hu.2.le hustar_mem.1.2⟩, not_lt.mp hnn⟩
      linarith [hu.2]
    have hustar_zero : f_old u_star = 0 := by
      refine le_antisymm ?_ hustar_mem.2
      by_contra hgt
      have hpos : 0 < f_old u_star := lt_of_not_ge hgt
      obtain ⟨δ_c, hδc_pos, hδc⟩ := Metric.continuousWithinAt_iff.mp
        (hf_cont u_star hustar_mem.1) (f_old u_star / 2) (half_pos hpos)
      let step_c := min (δ_c / 2) ((u_star - u₁) / 2)
      have hstep_pos : 0 < step_c := lt_min (half_pos hδc_pos) (half_pos (sub_pos.mpr hustar_gt))
      have hstep_le1 : step_c ≤ δ_c / 2 := min_le_left _ _
      have hstep_le2 : step_c ≤ (u_star - u₁) / 2 := min_le_right _ _
      let u_try := u_star - step_c
      have hut_Ico : u_try ∈ Ico u₁ u_star :=
        ⟨by change u₁ ≤ u_star - step_c; linarith,
         by change u_star - step_c < u_star; linarith⟩
      have hd_lt : dist u_try u_star < δ_c := by
        rw [Real.dist_eq, show u_try - u_star = - step_c by dsimp only [u_try]; ring,
          abs_neg, abs_of_pos hstep_pos]
        linarith
      have hval := hδc ⟨hut_Ico.1, le_trans hut_Ico.2.le hustar_mem.1.2⟩ hd_lt
      rw [Real.dist_eq] at hval
      have : 0 < f_old u_try := by linarith [(abs_lt.mp hval).1]
      linarith [hlt_before u_try hut_Ico]
    refine ⟨u_star, ⟨hustar_gt, hustar_mem.1.2⟩, ?_, fun u hu => ?_⟩
    · change u_star - D.L_trans (γ u_star) = 0 at hustar_zero; linarith
    · rw [S.hP_old_def]
      refine ⟨hγ.maps_to u ⟨hu.1, le_trans hu.2.le hustar_mem.1.2⟩, ?_⟩
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      have := hlt_before u hu
      change u - D.L_trans (γ u) < 0 at this
      linarith
  exact ⟨hpast_P_quant, hvert_down_P, hpast_P_old, hgraph_exit_on_causal⟩

private def thickenedSyncTruncPast4 {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ}
    {Φ : SpacetimePt4 → M} {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncSetup4 dev R Λ Φ W A D T) (z₀ : SpacetimePt4) : Set SpacetimePt4 :=
  {z : SpacetimePt4 | z ∈ S.P ∧ S.u_slice ≤ z 0 ∧ z 0 ≤ z₀ 0 ∧
    ∃ γ : ℝ → Vec3,
      IsSyncTimeCausalCurve4 T.g_sync S.P (z 0) (z₀ 0) γ ∧
      γ (z 0) = spatialPart4 z ∧ γ (z₀ 0) = spatialPart4 z₀}

private lemma thickenedSyncSetup_truncPast_props {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncSetup4 dev R Λ Φ W A D T) :
    (∀ z₀ ∈ S.P, thickenedSyncTruncPast4 S z₀ ⊆ S.P) ∧
    (∀ z₀ ∈ S.P, ∀ z ∈ thickenedSyncTruncPast4 S z₀, ∀ u ∈ Icc S.u_slice (z 0),
      mkSpacetimePt4 u (spatialPart4 z) ∈ thickenedSyncTruncPast4 S z₀) ∧
    (∀ z₀ ∈ S.P, IsCompact (thickenedSyncTruncPast4 S z₀)) ∧
    (∀ z₀ ∈ S.P, ∀ W_open : Set SpacetimePt4,
      IsOpen W_open → thickenedSyncTruncPast4 S z₀ ⊆ W_open →
      ∃ δ > 0, Metric.ball z₀ δ ⊆ S.P ∧
        ∀ z₁ ∈ Metric.ball z₀ δ, thickenedSyncTruncPast4 S z₁ ⊆ W_open) := by
  obtain ⟨hpast_P_quant, hvert_down_P, _, _⟩ := thickenedSyncSetup_past_barriers hΛ S
  let K_half : Set SpacetimePt4 := Metric.closedBall (0 : SpacetimePt4) (T.r_sync / 2)
  have hKhalf_comp : IsCompact K_half := isCompact_closedBall _ _
  have hKhalf_sub : K_half ⊆ T.U_sync := by
    rw [T.hU_sync_def]; exact Metric.closedBall_subset_ball (half_lt_self T.hr_sync_pos)
  have htruncPast_sub_P : ∀ z₀ ∈ S.P, thickenedSyncTruncPast4 S z₀ ⊆ S.P :=
    fun _ _ _ hz => hz.1
  have htruncPast_vert : ∀ z₀ ∈ S.P, ∀ z ∈ thickenedSyncTruncPast4 S z₀,
      ∀ u ∈ Icc S.u_slice (z 0),
      mkSpacetimePt4 u (spatialPart4 z) ∈ thickenedSyncTruncPast4 S z₀ := by
    intro z₀ _ z ⟨hz_P, _, hz_le_z0, γ, hγ, hγ_z, hγ_z0⟩ u ⟨hu_sl, hu_le⟩
    have hu_gt_base : S.u_base < u := lt_of_lt_of_le S.hu_base_lt_slice hu_sl
    have hzu_P : mkSpacetimePt4 u (spatialPart4 z) ∈ S.P := hvert_down_P z hz_P u ⟨hu_gt_base, hu_le⟩
    let γ_v : ℝ → Vec3 := fun _ => spatialPart4 z
    have hγ_v : IsSyncTimeCausalCurve4 T.g_sync S.P u (z 0) γ_v := by
      refine ⟨hu_le, fun s hs => hvert_down_P z hz_P s ⟨lt_of_lt_of_le hu_gt_base hs.1, hs.2⟩,
        LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp [γ_v], ?_⟩
      refine Eventually.of_forall fun s _ => ?_
      have h0 : (fun i : Fin 3 => deriv (fun _ : ℝ => spatialPart4 z i) s) = 0 := by ext i; simp
      change dotProduct (fun i : Fin 3 => deriv (fun _ : ℝ => spatialPart4 z i) s) _ ≤ 1
      rw [h0, zero_dotProduct]; norm_num
    obtain ⟨hγ_cat, hcat1, hcat2⟩ := hγ_v.trans hγ hγ_z.symm
    refine ⟨hzu_P, ?_, ?_, fun s => if s ≤ z 0 then γ_v s else γ s, ?_, ?_, ?_⟩
    · rw [mkSpacetimePt4_zero]; exact hu_sl
    · rw [mkSpacetimePt4_zero]; exact le_trans hu_le hz_le_z0
    · rw [mkSpacetimePt4_zero]; exact hγ_cat
    · rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, hcat1 u ⟨le_rfl, hu_le⟩]
    · rw [hcat2 (z₀ 0) ⟨hz_le_z0, le_rfl⟩, hγ_z0]
  have htrunc_seq_limit : ∀ z₀ ∈ S.P, ∀ (w_seq z_seq : ℕ → SpacetimePt4),
      (∀ n : ℕ, w_seq n ∈ S.P ∧ z_seq n ∈ thickenedSyncTruncPast4 S (w_seq n)) →
      Tendsto w_seq atTop (nhds z₀) →
      ∃ (z_star : SpacetimePt4) (φ : ℕ → ℕ),
        StrictMono φ ∧ z_star ∈ thickenedSyncTruncPast4 S z₀ ∧
        Tendsto (z_seq ∘ φ) atTop (nhds z_star) := by
    intro z₀ hz₀ w_seq z_seq hwz hwt
    obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp S.hP_open z₀ hz₀
    let r₀ : ℝ := r₁ / 2
    have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
    let K_w : Set SpacetimePt4 := Metric.closedBall z₀ r₀
    have hKw_comp : IsCompact K_w := isCompact_closedBall z₀ r₀
    have hKw_sub_P : K_w ⊆ S.P :=
      (Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_ball
    have hex_margins : ∃ (η_fr η_Ft : ℝ), 0 < η_fr ∧ 0 < η_Ft ∧
        ∀ w ∈ K_w,
          ‖spatialPart4 w‖ ≤ (S.r_base - (5 / 4 : ℝ) * (w 0 - S.u_base)) - η_fr ∧
          S.F_top w ≤ - η_Ft := by
      have hKw_ne : K_w.Nonempty := ⟨z₀, Metric.mem_closedBall_self hr₀_pos.le⟩
      let g_fr : SpacetimePt4 → ℝ := fun w =>
        (S.r_base - (5 / 4 : ℝ) * (w 0 - S.u_base)) - ‖spatialPart4 w‖
      have hgfr_cont : ContinuousOn g_fr K_w :=
        ((continuous_const.sub (continuous_const.mul ((coordCLM4 0).continuous.sub continuous_const))).sub
          (continuous_norm.comp continuous_spatialPart4)).continuousOn
      obtain ⟨w₁, hw₁_mem, hw₁_min⟩ := hKw_comp.exists_isMinOn hKw_ne hgfr_cont
      have hgfr_pos : 0 < g_fr w₁ := by
        have hp1 := hKw_sub_P hw₁_mem; rw [S.hP_def] at hp1
        change 0 < (S.r_base - (5 / 4 : ℝ) * (w₁ 0 - S.u_base)) - ‖spatialPart4 w₁‖
        linarith [hp1.2.1]
      obtain ⟨w₂, hw₂_mem, hw₂_min⟩ := hKw_comp.exists_isMinOn hKw_ne
        ((S.hF_top_cont.mono (hKw_sub_P.trans S.hP_sub_sync)).neg)
      have hFt_pos : 0 < - S.F_top w₂ := by
        have hp2 := hKw_sub_P hw₂_mem; rw [S.hP_def] at hp2
        linarith [hp2.2.2]
      refine ⟨g_fr w₁, - S.F_top w₂, hgfr_pos, hFt_pos, fun w hw => ⟨?_, ?_⟩⟩
      · have h1 : g_fr w₁ ≤ g_fr w := hw₁_min hw
        have h2 : g_fr w = (S.r_base - (5 / 4 : ℝ) * (w 0 - S.u_base)) - ‖spatialPart4 w‖ := rfl
        linarith
      · have h2 : - S.F_top w₂ ≤ - S.F_top w := hw₂_min hw
        linarith
    obtain ⟨η_fr, η_Ft, hηfr_pos, hηFt_pos, hKw_margins⟩ := hex_margins
    have hev_Kw : ∀ᶠ n : ℕ in atTop, w_seq n ∈ K_w :=
      hwt.eventually (Metric.closedBall_mem_nhds z₀ hr₀_pos)
    rw [Filter.eventually_atTop] at hev_Kw
    obtain ⟨N₀, hN₀⟩ := hev_Kw
    let wn : ℕ → SpacetimePt4 := fun n => w_seq (n + N₀)
    let zn : ℕ → SpacetimePt4 := fun n => z_seq (n + N₀)
    have hwn_Kw : ∀ n : ℕ, wn n ∈ K_w := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hzn_tr : ∀ n : ℕ, zn n ∈ thickenedSyncTruncPast4 S (wn n) := fun n => (hwz (n + N₀)).2
    have hwn_tend : Tendsto wn atTop (nhds z₀) := hwt.comp (tendsto_add_atTop_nat N₀)
    let a_lo : ℝ := S.u_slice
    let b_hi : ℝ := T.r_sync / 8
    have hab_lo_hi : a_lo ≤ b_hi := by
      change S.u_slice ≤ T.r_sync / 8
      linarith [S.hu_slice_neg, T.hr_sync_pos]
    let η_Ft_decay : ℝ := Real.exp (- S.C_H * (b_hi - a_lo)) * η_Ft
    have hηFt_d_pos : 0 < η_Ft_decay := mul_pos (Real.exp_pos _) hηFt_pos
    let K_safe : Set SpacetimePt4 :=
      {z : SpacetimePt4 | a_lo ≤ z 0 ∧ z 0 ≤ b_hi ∧
        ‖spatialPart4 z‖ ≤ (S.r_base - (5 / 4 : ℝ) * (z 0 - S.u_base)) - η_fr ∧
        S.F_top z ≤ - η_Ft_decay}
    have hKsafe_sub_P : K_safe ⊆ S.P := by
      intro z ⟨ha, _, hfr, hFt⟩
      rw [S.hP_def]
      exact ⟨lt_of_lt_of_le S.hu_base_lt_slice ha, by linarith, by linarith⟩
    have hKsafe_sub_Kh : K_safe ⊆ K_half := hKsafe_sub_P.trans S.hP_sub_Khalf
    have hKsafe_comp : IsCompact K_safe := by
      refine hKhalf_comp.of_isClosed_subset ?_ hKsafe_sub_Kh
      let φ_fr : SpacetimePt4 → ℝ := fun z =>
        (S.r_base - (5 / 4 : ℝ) * (z 0 - S.u_base)) - η_fr
      have hφ_cont : Continuous φ_fr :=
        (continuous_const.sub (continuous_const.mul ((coordCLM4 0).continuous.sub continuous_const))).sub
          continuous_const
      have h1a : IsClosed {z : SpacetimePt4 | a_lo ≤ (coordCLM4 0) z} :=
        isClosed_le continuous_const (coordCLM4 0).continuous
      have h1b : IsClosed {z : SpacetimePt4 | (coordCLM4 0) z ≤ b_hi} :=
        isClosed_le (coordCLM4 0).continuous continuous_const
      have h1c : IsClosed {z : SpacetimePt4 | ‖spatialPart4 z‖ ≤ φ_fr z} :=
        isClosed_le (continuous_norm.comp continuous_spatialPart4) hφ_cont
      have h2 : IsClosed {z ∈ K_half | S.F_top z ≤ - η_Ft_decay} :=
        (S.hF_top_cont.mono hKhalf_sub).preimage_isClosed_of_isClosed
          Metric.isClosed_closedBall isClosed_Iic
      have heq : K_safe =
          (({z : SpacetimePt4 | a_lo ≤ (coordCLM4 0) z} ∩
            {z : SpacetimePt4 | (coordCLM4 0) z ≤ b_hi}) ∩
           {z : SpacetimePt4 | ‖spatialPart4 z‖ ≤ φ_fr z}) ∩
          {z ∈ K_half | S.F_top z ≤ - η_Ft_decay} := by
        ext z
        constructor
        · intro hz
          exact ⟨⟨⟨hz.1, hz.2.1⟩, hz.2.2.1⟩, hKsafe_sub_Kh hz, hz.2.2.2⟩
        · rintro ⟨⟨⟨ha, hb⟩, hc⟩, _, hd⟩
          exact ⟨ha, hb, hc, hd⟩
      rw [heq]
      exact ((h1a.inter h1b).inter h1c).inter h2
    have hex_γ : ∀ n : ℕ, ∃ γ : ℝ → Vec3,
        IsSyncTimeCausalCurve4 T.g_sync S.P (zn n 0) (wn n 0) γ ∧
        γ (zn n 0) = spatialPart4 (zn n) ∧ γ (wn n 0) = spatialPart4 (wn n) :=
      fun n => (hzn_tr n).2.2.2
    choose γ_raw hγ_raw using hex_γ
    let u₁_s : ℕ → ℝ := fun n => zn n 0
    let u₂_s : ℕ → ℝ := fun n => wn n 0
    let γ_ext : ℕ → ℝ → Vec3 := fun n u =>
      γ_raw n (max (u₁_s n) (min (u₂_s n) u))
    have hu_rng : ∀ n : ℕ, a_lo ≤ u₁_s n ∧ u₁_s n ≤ u₂_s n ∧ u₂_s n ≤ b_hi := fun n =>
      ⟨(hzn_tr n).2.1, (hzn_tr n).2.2.1, (S.hP_u_lt _ (hKw_sub_P (hwn_Kw n))).le⟩
    have hγ_ext_eq : ∀ n : ℕ, ∀ u ∈ Icc (u₁_s n) (u₂_s n), γ_ext n u = γ_raw n u := by
      intro n u hu
      dsimp only [γ_ext]; rw [min_eq_right hu.2, max_eq_right hu.1]
    have hγ_ext_lip3 : ∀ n : ℕ, LipschitzOnWith 3 (γ_ext n) (Icc a_lo b_hi) := by
      intro n
      refine LipschitzOnWith.of_dist_le_mul fun r₁ _ r₂ _ => ?_
      let c_n : ℝ → ℝ := fun r => max (u₁_s n) (min (u₂_s n) r)
      have hcn_mem : ∀ r : ℝ, c_n r ∈ Icc (u₁_s n) (u₂_s n) := fun r =>
        ⟨le_max_left _ _, max_le (hu_rng n).2.1 (min_le_left _ _)⟩
      have hcn_lip : dist (c_n r₁) (c_n r₂) ≤ dist r₁ r₂ := by
        dsimp only [c_n]
        exact (LipschitzWith.id.const_min (u₂_s n) |>.const_max (u₁_s n)).dist_le_mul r₁ r₂ |>.trans
          (by simp)
      calc dist (γ_ext n r₁) (γ_ext n r₂)
          ≤ (2 : NNReal) * dist (c_n r₁) (c_n r₂) :=
            (hγ_raw n).1.lipschitz.dist_le_mul _ (hcn_mem r₁) _ (hcn_mem r₂)
        _ ≤ (3 : NNReal) * dist r₁ r₂ :=
            le_trans (mul_le_mul_of_nonneg_left hcn_lip (by norm_num))
              (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)
    have hγ_ext_Ksafe : ∀ n : ℕ, ∀ u ∈ Icc (u₁_s n) (u₂_s n),
        mkSpacetimePt4 u (γ_ext n u) ∈ K_safe := by
      intro n u hu
      rw [hγ_ext_eq n u hu]
      have hγ_sync : IsSyncTimeCausalCurve4 T.g_sync T.U_sync (u₁_s n) (u₂_s n) (γ_raw n) :=
        ⟨(hγ_raw n).1.le_u, fun s hs => S.hP_sub_sync ((hγ_raw n).1.maps_to s hs),
         (hγ_raw n).1.lipschitz, (hγ_raw n).1.ae_spatial_speed⟩
      have hw_end : mkSpacetimePt4 (u₂_s n) (γ_raw n (u₂_s n)) = wn n := by
        rw [(hγ_raw n).2.2]; exact mkSpacetimePt4_eta (wn n)
      obtain ⟨_, hfr_q, hFt_q⟩ := hpast_P_quant
        (lt_of_lt_of_le S.hu_base_lt_slice (hu_rng n).1) (hu_rng n).2.1 hγ_sync
        (hw_end ▸ hKw_sub_P (hwn_Kw n)) u hu
      obtain ⟨hw_fr, hw_Ft⟩ := hKw_margins (wn n) (hwn_Kw n)
      rw [hw_end] at hFt_q
      have hfr_w : ‖γ_raw n (u₂_s n)‖ ≤ (S.r_base - (5 / 4 : ℝ) * (u₂_s n - S.u_base)) - η_fr := by
        rw [(hγ_raw n).2.2]; exact hw_fr
      change a_lo ≤ (mkSpacetimePt4 u (γ_raw n u)) 0 ∧
        (mkSpacetimePt4 u (γ_raw n u)) 0 ≤ b_hi ∧
        ‖spatialPart4 (mkSpacetimePt4 u (γ_raw n u))‖ ≤
          (S.r_base - (5 / 4 : ℝ) * ((mkSpacetimePt4 u (γ_raw n u)) 0 - S.u_base)) - η_fr ∧
        S.F_top (mkSpacetimePt4 u (γ_raw n u)) ≤ - η_Ft_decay
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      refine ⟨le_trans (hu_rng n).1 hu.1, le_trans hu.2 (hu_rng n).2.2, by linarith, ?_⟩
      have hexp_ge : Real.exp (- S.C_H * (b_hi - a_lo)) ≤ Real.exp (- S.C_H * (u₂_s n - u)) :=
        Real.exp_le_exp.mpr (by
          have hlen : u₂_s n - u ≤ b_hi - a_lo := by
            linarith [(hu_rng n).1, hu.1, (hu_rng n).2.2]
          nlinarith [S.hC_H_pos, hlen])
      have hm1 : Real.exp (- S.C_H * (u₂_s n - u)) * S.F_top (wn n) ≤
          Real.exp (- S.C_H * (u₂_s n - u)) * (- η_Ft) :=
        mul_le_mul_of_nonneg_left hw_Ft (Real.exp_pos _).le
      have hm2 : Real.exp (- S.C_H * (u₂_s n - u)) * (- η_Ft) ≤ - η_Ft_decay := by
        dsimp only [η_Ft_decay]; nlinarith [hηFt_pos, hexp_ge]
      exact le_trans hFt_q (le_trans hm1 hm2)
    have hγ_ext_speed : ∀ n : ℕ, ∀ᵐ u : ℝ ∂volume, u ∈ Ioo (u₁_s n) (u₂_s n) →
        let w : Fin 3 → ℝ := fun i => deriv (fun r => γ_ext n r i) u
        dotProduct w ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 u (γ_ext n u))).mulVec w) ≤
          1 + (0 : ℝ) := by
      intro n
      filter_upwards [(hγ_raw n).1.ae_spatial_speed] with u hsp hu_ioo
      have hev : ∀ i : Fin 3, (fun r => γ_ext n r i) =ᶠ[nhds u] (fun r => γ_raw n r i) := by
        intro i
        filter_upwards [Ioo_mem_nhds hu_ioo.1 hu_ioo.2] with r hr
        rw [hγ_ext_eq n r (Ioo_subset_Icc_self hr)]
      have hw : (fun i : Fin 3 => deriv (fun r => γ_ext n r i) u) =
          fun i : Fin 3 => deriv (fun r => γ_raw n r i) u := funext fun i => (hev i).deriv_eq
      rw [hγ_ext_eq n u (Ioo_subset_Icc_self hu_ioo), add_zero]
      simpa only [hw] using hsp hu_ioo
    have hg_sync_cont : ∀ i j : Fin 3,
        ContinuousOn (fun z => admSpatialBlock4 T.g_sync z i j) K_safe :=
      fun i j => ((T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn).mono
        (hKsafe_sub_P.trans S.hP_sub_sync)
    obtain ⟨ψ, u₁_star, u₂_star, γ_star, hψ_mono, hu1_ge, hu12_st, _,
      hu1_t, hu2_t, _, hunif_st, hγst_causal⟩ :=
      arzela_ascoli_approxSyncTimeCausal4 hKsafe_comp
        (fun z hz => T.hg_sync_sync z (S.hP_sub_sync (hKsafe_sub_P hz)))
        (fun z hz => T.hg_sync_vac.lorentzian.symm z (S.hP_sub_sync (hKsafe_sub_P hz)))
        (fun z hz => T.hg_sync_near_mink z (S.hP_sub_sync (hKsafe_sub_P hz)))
        hg_sync_cont hab_lo_hi hu_rng (fun _ => le_rfl) tendsto_const_nhds
        hγ_ext_lip3 hγ_ext_Ksafe hγ_ext_speed
    have hu2_eq_z0 : u₂_star = z₀ 0 := by
      have ht2 : Tendsto (u₂_s ∘ ψ) atTop (nhds (z₀ 0)) :=
        (((coordCLM4 0).continuous.tendsto z₀).comp hwn_tend).comp hψ_mono.tendsto_atTop
      exact tendsto_nhds_unique hu2_t ht2
    let z_star : SpacetimePt4 := mkSpacetimePt4 u₁_star (γ_star u₁_star)
    have hz_star_K : z_star ∈ K_safe := hγst_causal.maps_to u₁_star ⟨le_rfl, hu12_st⟩
    have hγ_end_tend : ∀ (u_fn : ℕ → ℝ) (u_lim : ℝ),
        (∀ k : ℕ, u_fn k ∈ Icc a_lo b_hi) →
        u_lim ∈ Icc a_lo b_hi →
        Tendsto u_fn atTop (nhds u_lim) →
        Tendsto (fun k : ℕ => γ_ext (ψ k) (u_fn k)) atTop (nhds (γ_star u_lim)) := by
      intro u_fn u_lim huf_mem hul_mem huf_t
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [huf_t.eventually (Metric.ball_mem_nhds u_lim (by positivity : 0 < ε / 6)),
        hunif_st (ε / 2) (half_pos hε)] with k hk1 hk2
      rw [Real.dist_eq] at hk1
      rw [dist_eq_norm]
      have hlip_d : ‖γ_ext (ψ k) (u_fn k) - γ_ext (ψ k) u_lim‖ ≤ 3 * |u_fn k - u_lim| := by
        have h1 := (hγ_ext_lip3 (ψ k)).dist_le_mul (u_fn k) (huf_mem k) u_lim hul_mem
        rwa [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat] at h1
      have htr := norm_add_le (γ_ext (ψ k) (u_fn k) - γ_ext (ψ k) u_lim)
        (γ_ext (ψ k) u_lim - γ_star u_lim)
      have heq : (γ_ext (ψ k) (u_fn k) - γ_ext (ψ k) u_lim) +
          (γ_ext (ψ k) u_lim - γ_star u_lim) = γ_ext (ψ k) (u_fn k) - γ_star u_lim := by abel
      rw [heq] at htr
      linarith [hk2 u_lim hul_mem]
    have hγ_u2_eq : γ_star (z₀ 0) = spatialPart4 z₀ := by
      have ht1 := hγ_end_tend (fun k => u₂_s (ψ k)) u₂_star
        (fun k => ⟨le_trans (hu_rng (ψ k)).1 (hu_rng (ψ k)).2.1, (hu_rng (ψ k)).2.2⟩)
        ⟨le_trans hu1_ge hu12_st, hu2_eq_z0 ▸ (S.hP_u_lt z₀ hz₀).le⟩ hu2_t
      have heq_seq : (fun k : ℕ => γ_ext (ψ k) (u₂_s (ψ k))) =
          fun k : ℕ => spatialPart4 (wn (ψ k)) := by
        ext k i
        rw [hγ_ext_eq (ψ k) (u₂_s (ψ k)) ⟨(hu_rng (ψ k)).2.1, le_rfl⟩, (hγ_raw (ψ k)).2.2]
      rw [heq_seq, hu2_eq_z0] at ht1
      have ht2 : Tendsto (fun k : ℕ => spatialPart4 (wn (ψ k))) atTop (nhds (spatialPart4 z₀)) :=
        ((continuous_spatialPart4.tendsto z₀).comp hwn_tend).comp hψ_mono.tendsto_atTop
      exact tendsto_nhds_unique ht1 ht2
    have hzn_tend : Tendsto (fun k : ℕ => zn (ψ k)) atTop (nhds z_star) := by
      have ht_sp := hγ_end_tend (fun k => u₁_s (ψ k)) u₁_star
        (fun k => ⟨(hu_rng (ψ k)).1, le_trans (hu_rng (ψ k)).2.1 (hu_rng (ψ k)).2.2⟩)
        ⟨hu1_ge, le_trans hu12_st (hu2_eq_z0 ▸ (S.hP_u_lt z₀ hz₀).le)⟩ hu1_t
      have heq_seq : (fun k : ℕ => γ_ext (ψ k) (u₁_s (ψ k))) =
          fun k : ℕ => spatialPart4 (zn (ψ k)) := by
        ext k i
        rw [hγ_ext_eq (ψ k) (u₁_s (ψ k)) ⟨le_rfl, (hu_rng (ψ k)).2.1⟩, (hγ_raw (ψ k)).2.1]
      rw [heq_seq] at ht_sp
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun k : ℕ => |u₁_s (ψ k) - u₁_star| +
          ‖spatialPart4 (zn (ψ k)) - γ_star u₁_star‖) atTop (nhds 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu1_t).add
          (tendsto_iff_norm_sub_tendsto_zero.mp ht_sp)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0
      have hzn_eq : zn (ψ k) = mkSpacetimePt4 (u₁_s (ψ k)) (spatialPart4 (zn (ψ k))) :=
        (mkSpacetimePt4_eta (zn (ψ k))).symm
      rw [hzn_eq]
      exact mkSpacetimePt4_sub_norm_le_add (u₁_s (ψ k)) u₁_star
        (spatialPart4 (zn (ψ k))) (γ_star u₁_star)
    let φ_shift : ℕ → ℕ := fun k => ψ k + N₀
    have hφ_shift_mono : StrictMono φ_shift := fun k₁ k₂ hlt => Nat.add_lt_add_right (hψ_mono hlt) N₀
    have hz_star_tr : z_star ∈ thickenedSyncTruncPast4 S z₀ := by
      refine ⟨hKsafe_sub_P hz_star_K, ?_, ?_, γ_star, ?_, ?_, hγ_u2_eq⟩
      · rw [mkSpacetimePt4_zero]; exact hu1_ge
      · rw [mkSpacetimePt4_zero, ← hu2_eq_z0]; exact hu12_st
      · rw [mkSpacetimePt4_zero, ← hu2_eq_z0]
        exact ⟨hγst_causal.le_u, fun s hs => hKsafe_sub_P (hγst_causal.maps_to s hs),
          hγst_causal.lipschitz, hγst_causal.ae_spatial_speed⟩
      · rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
    exact ⟨z_star, φ_shift, hφ_shift_mono, hz_star_tr, hzn_tend⟩
  have htruncPast_compact : ∀ z₀ ∈ S.P, IsCompact (thickenedSyncTruncPast4 S z₀) := by
    intro z₀ hz₀
    rw [isCompact_iff_isSeqCompact]
    intro z_seq hz_mem
    obtain ⟨z_star, φ, hφ_mono, hz_star_tr, hzt⟩ :=
      htrunc_seq_limit z₀ hz₀ (fun _ => z₀) z_seq (fun n => ⟨hz₀, hz_mem n⟩) tendsto_const_nhds
    exact ⟨z_star, hz_star_tr, φ, hφ_mono, hzt⟩
  have htruncPast_usc : ∀ z₀ ∈ S.P, ∀ W_open : Set SpacetimePt4,
      IsOpen W_open → thickenedSyncTruncPast4 S z₀ ⊆ W_open →
      ∃ δ > 0, Metric.ball z₀ δ ⊆ S.P ∧
        ∀ z₁ ∈ Metric.ball z₀ δ, thickenedSyncTruncPast4 S z₁ ⊆ W_open := by
    intro z₀ hz₀ W_open hW_open hsub_W
    obtain ⟨r_P, hrP_pos, hrP_ball⟩ := Metric.isOpen_iff.mp S.hP_open z₀ hz₀
    by_contra hnone
    have hfail_n : ∀ n : ℕ, ∃ w z : SpacetimePt4,
        w ∈ Metric.ball z₀ (min (r_P / 2) (1 / ((n : ℝ) + 1))) ∧
        z ∈ thickenedSyncTruncPast4 S w ∧ z ∉ W_open := by
      intro n
      let δ_n := min (r_P / 2) (1 / ((n : ℝ) + 1))
      have hδn_pos : 0 < δ_n := lt_min (half_pos hrP_pos) (by positivity)
      have hδn_P : Metric.ball z₀ δ_n ⊆ S.P :=
        (Metric.ball_subset_ball (le_trans (min_le_left _ _) (half_le_self hrP_pos.le))).trans hrP_ball
      by_contra hall_ok
      apply hnone
      refine ⟨δ_n, hδn_pos, hδn_P, fun w hw z hz => ?_⟩
      by_contra hz_not
      exact hall_ok ⟨w, z, hw, hz, hz_not⟩
    choose w_seq z_seq hw_ball hz_tr hz_notW using hfail_n
    have hw_in_P : ∀ n : ℕ, w_seq n ∈ S.P := fun n =>
      hrP_ball (Metric.ball_subset_ball
        (le_trans (min_le_left _ _) (half_le_self hrP_pos.le)) (hw_ball n))
    have hw_tend : Tendsto w_seq atTop (nhds z₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have hlt := lt_of_lt_of_le (Metric.mem_ball.mp (hw_ball n)) (min_le_right _ _)
      have h1 : 1 / ((n : ℝ) + 1) < ε := by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hn_pos]
        have hN_lt : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
        have hεN : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact lt_trans hlt h1
    obtain ⟨z_star, φ, _, hz_star_tr, hzt⟩ :=
      htrunc_seq_limit z₀ hz₀ w_seq z_seq (fun n => ⟨hw_in_P n, hz_tr n⟩) hw_tend
    have hz_star_W : z_star ∈ W_open := hsub_W hz_star_tr
    have hev_W := hzt.eventually (hW_open.mem_nhds hz_star_W)
    obtain ⟨k, hk⟩ := hev_W.exists
    exact hz_notW (φ k) hk
  exact ⟨htruncPast_sub_P, htruncPast_vert, htruncPast_compact, htruncPast_usc⟩

set_option maxHeartbeats 800000 in
private lemma thickenedSyncSetup_sync_pushup {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncSetup4 dev R Λ Φ W A D T) :
    ∀ p ∈ S.P, S.u_slice ≤ p 0 → ∀ z ∈ thickenedSyncTruncPast4 S p,
      ∀ η > 0, S.u_base < z 0 - η →
        mkSpacetimePt4 (z 0 - η) (spatialPart4 z) ∈ S.P ∧
        ∃ δ_near > 0, Metric.ball p δ_near ⊆ S.P ∧
          ∀ p₁ ∈ Metric.ball p δ_near,
            ∃ (a_seg b_seg : ℝ) (σ : ℝ → SpacetimePt4),
              a_seg < b_seg ∧
              IsSyncFutureCausalSeg4 T.g_sync S.P a_seg b_seg σ ∧
              σ a_seg = mkSpacetimePt4 (z 0 - η) (spatialPart4 z) ∧
              σ b_seg = p₁ := by
  obtain ⟨_, hvert_down_P, _, _⟩ := thickenedSyncSetup_past_barriers hΛ S
  have hsync_quad_expand : ∀ q ∈ S.P, ∀ v : Fin 4 → ℝ,
      dotProduct v ((T.g_sync q).mulVec v) =
        - (v 0) ^ 2 +
          dotProduct (fun i : Fin 3 => v (spatialIdx4 i))
            ((admSpatialBlock4 T.g_sync q).mulVec (fun i : Fin 3 => v (spatialIdx4 i))) := by
    intro q hq v
    obtain ⟨hg00, hg0i⟩ := T.hg_sync_sync q (S.hP_sub_sync hq)
    have h01 : T.g_sync q 0 1 = 0 := (hg0i 0).1
    have h10 : T.g_sync q 1 0 = 0 := (hg0i 0).2
    have h02 : T.g_sync q 0 2 = 0 := (hg0i 1).1
    have h20 : T.g_sync q 2 0 = 0 := (hg0i 1).2
    have h03 : T.g_sync q 0 3 = 0 := (hg0i 2).1
    have h30 : T.g_sync q 3 0 = 0 := (hg0i 2).2
    have hsp0 : spatialIdx4 0 = 1 := rfl
    have hsp1 : spatialIdx4 1 = 2 := rfl
    have hsp2 : spatialIdx4 2 = 3 := rfl
    dsimp only [admSpatialBlock4, Matrix.of_apply, dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, hsp0, hsp1, hsp2]
    rw [hg00, h01, h10, h02, h20, h03, h30]; ring
  intro p hp _ z ⟨hz_P, _, hzu_le_pu, γ, hγ, hγ_z, hγ_p⟩ η hη hu_eta
  let z_η : SpacetimePt4 := mkSpacetimePt4 (z 0 - η) (spatialPart4 z)
  have hz_η_P : z_η ∈ S.P := hvert_down_P z hz_P (z 0 - η) ⟨hu_eta, by linarith⟩
  refine ⟨hz_η_P, ?_⟩
  obtain ⟨r_pP, hr_pP_pos, hr_pP_ball⟩ := Metric.isOpen_iff.mp S.hP_open p hp
  by_cases heq_u : z 0 = p 0
  · have hsp_eq : spatialPart4 z = spatialPart4 p := by rw [← hγ_z, heq_u, hγ_p]
    let σ₀ : ℝ → SpacetimePt4 := fun s => (1 - s) • z_η + s • p
    have hσ₀_cont : Continuous σ₀ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hσ₀_in_P : ∀ s ∈ Icc (0 : ℝ) 1, σ₀ s ∈ S.P := by
      intro s hs
      have hσ₀_eq : σ₀ s = mkSpacetimePt4 ((1 - s) * (p 0 - η) + s * p 0) (spatialPart4 p) := by
        ext μ; fin_cases μ
        · change (1 - s) * (z 0 - η) + s * p 0 = (1 - s) * (p 0 - η) + s * p 0
          rw [heq_u]
        · change (1 - s) * spatialPart4 z 0 + s * spatialPart4 p 0 = spatialPart4 p 0
          rw [hsp_eq]; ring
        · change (1 - s) * spatialPart4 z 1 + s * spatialPart4 p 1 = spatialPart4 p 1
          rw [hsp_eq]; ring
        · change (1 - s) * spatialPart4 z 2 + s * spatialPart4 p 2 = spatialPart4 p 2
          rw [hsp_eq]; ring
      rw [hσ₀_eq]
      exact hvert_down_P p hp _ ⟨by nlinarith [hs.1, hs.2, hu_eta, heq_u], by nlinarith [hs.1, hs.2, hη]⟩
    obtain ⟨δ_seg, hδseg_pos, hδseg_ball⟩ :=
      isCompact_exists_uniform_ball_subset (isCompact_Icc.image hσ₀_cont)
        ⟨σ₀ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ S.hP_open
        (fun _ ⟨s, hs, hsq⟩ => hsq ▸ hσ₀_in_P s hs)
    let δ_near : ℝ := min (r_pP / 2) (min (δ_seg / 2) (η / 4))
    have hδnear_pos : 0 < δ_near :=
      lt_min (half_pos hr_pP_pos) (lt_min (half_pos hδseg_pos) (by positivity))
    have hδnear_P : Metric.ball p δ_near ⊆ S.P :=
      (Metric.ball_subset_ball (le_trans (min_le_left _ _) (half_le_self hr_pP_pos.le))).trans hr_pP_ball
    refine ⟨δ_near, hδnear_pos, hδnear_P, fun p₁ hp₁ => ?_⟩
    have hp1_norm : ‖p₁ - p‖ < δ_near := by rwa [Metric.mem_ball, dist_eq_norm] at hp₁
    let σ : ℝ → SpacetimePt4 := fun s => (1 - s) • z_η + s • p₁
    obtain ⟨C_σ, hσ_lip⟩ : ∃ C_σ : NNReal, LipschitzOnWith C_σ σ (Icc 0 1) := by
      let C_nn : NNReal := ⟨‖p₁ - z_η‖, norm_nonneg _⟩
      refine ⟨C_nn, LipschitzOnWith.of_dist_le_mul fun r₁ _ r₂ _ => ?_⟩
      change dist (σ r₁) (σ r₂) ≤ ‖p₁ - z_η‖ * dist r₁ r₂
      rw [dist_eq_norm, Real.dist_eq]
      have hrew : σ r₁ - σ r₂ = (r₁ - r₂) • (p₁ - z_η) := by dsimp only [σ]; module
      rw [hrew, norm_smul, Real.norm_eq_abs, mul_comm]
    have hσ_maps : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ S.P := by
      intro s hs
      apply hδseg_ball (σ₀ s) ⟨s, hs, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hrew : σ s - σ₀ s = s • (p₁ - p) := by dsimp only [σ, σ₀]; module
      rw [hrew, norm_smul, Real.norm_of_nonneg hs.1]
      have hle : δ_near ≤ δ_seg / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hm : s * ‖p₁ - p‖ ≤ 1 * (δ_seg / 2) :=
        mul_le_mul hs.2 (le_trans hp1_norm.le hle) (norm_nonneg _) zero_le_one
      linarith [hδseg_pos]
    refine ⟨0, 1, σ, zero_lt_one, ⟨zero_le_one, hσ_maps, ⟨C_σ, hσ_lip⟩, ?_⟩,
      by simp [σ, z_η], by simp [σ]⟩
    refine Eventually.of_forall fun s hs => ?_
    dsimp only
    have hd_μ : ∀ μ : Fin 4, deriv (fun r => σ r μ) s = (p₁ - z_η) μ := by
      intro μ
      have heq_f : (fun r : ℝ => σ r μ) = fun r => z_η μ + r * (p₁ μ - z_η μ) := by
        ext r; dsimp only [σ]; simp [PiLp.add_apply, PiLp.smul_apply]; ring
      rw [heq_f]
      have hd : HasDerivAt (fun r : ℝ => z_η μ + r * (p₁ μ - z_η μ)) (p₁ μ - z_η μ) s := by
        simpa using ((hasDerivAt_id s).mul_const (p₁ μ - z_η μ)).const_add (z_η μ)
      exact hd.deriv
    simp_rw [hd_μ]
    rw [hsync_quad_expand (σ s) (hσ_maps s (Ioo_subset_Icc_self hs))]
    have hp1_d : ‖p₁ - p‖ < η / 4 :=
      lt_of_lt_of_le hp1_norm (le_trans (min_le_right _ _) (min_le_right _ _))
    have hv0_ge : (3 / 4 : ℝ) * η ≤ (p₁ - z_η) 0 := by
      have h0_d : |p₁ 0 - p 0| ≤ ‖p₁ - p‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p₁ - p) 0
      have hzη0 : z_η 0 = p 0 - η := by change z 0 - η = p 0 - η; rw [heq_u]
      change (3 / 4 : ℝ) * η ≤ p₁ 0 - z_η 0
      rw [hzη0]; linarith [(abs_le.mp h0_d).1]
    let v_sp_euc : Vec3 := spatialPart4 (p₁ - z_η)
    have hvsp_le : ‖v_sp_euc‖ ≤ η / 4 := by
      have h1 : v_sp_euc = spatialPart4 (p₁ - p) := by
        dsimp only [v_sp_euc]
        rw [spatialPart4_sub_eq, spatialPart4_sub_eq]
        change spatialPart4 p₁ - spatialPart4 (mkSpacetimePt4 (z 0 - η) (spatialPart4 z)) =
          spatialPart4 p₁ - spatialPart4 p
        rw [spatialPart4_mkSpacetimePt4, hsp_eq]
      rw [h1]
      exact le_trans (spatialPart4_norm_le_self (p₁ - p)) hp1_d.le
    obtain ⟨_, hwb, _⟩ := sync_near_mink_spatial_bounds
      (T.hg_sync_sync _ (S.hP_sub_sync (hσ_maps s (Ioo_subset_Icc_self hs))))
      (T.hg_sync_near_mink _ (S.hP_sub_sync (hσ_maps s (Ioo_subset_Icc_self hs))))
    have hsp_q := (hwb v_sp_euc).2
    have hvsp_fun : (fun i : Fin 3 => (p₁ - z_η) (spatialIdx4 i)) = fun i : Fin 3 => v_sp_euc i := rfl
    rw [hvsp_fun]
    have hsp_sq : ‖v_sp_euc‖ ^ 2 ≤ (η / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvsp_le 2
    have hv0_sq : ((3 / 4 : ℝ) * η) ^ 2 ≤ ((p₁ - z_η) 0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hv0_ge 2
    exact ⟨by nlinarith [hsp_q, hsp_sq, hv0_sq], by linarith [hv0_ge, hη]⟩
  · let u_z : ℝ := z 0
    let u_p : ℝ := p 0
    have hlt_u : u_z < u_p := lt_of_le_of_ne hzu_le_pu heq_u
    let Δu : ℝ := u_p - u_z
    have hΔu_pos : 0 < Δu := sub_pos.mpr hlt_u
    let x_z : Vec3 := spatialPart4 z
    let x_p : Vec3 := spatialPart4 p
    let K_curv : Set SpacetimePt4 :=
      (fun τ : ℝ => mkSpacetimePt4 τ (γ τ)) '' Icc u_z u_p
    have hKcurv_cont : ContinuousOn (fun τ : ℝ => mkSpacetimePt4 τ (γ τ)) (Icc u_z u_p) := by
      have heq : (fun τ : ℝ => mkSpacetimePt4 τ (γ τ)) = fun τ =>
          τ • basisE4 0 + ∑ j : Fin 3, (γ τ j) • basisE4 (spatialIdx4 j) := by
        ext τ ν; rw [mkSpacetimePt4_eq_basis_sum]
      rw [heq]
      exact (continuousOn_id.smul continuousOn_const).add (continuousOn_finsetSum _ fun j _ =>
        (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.continuousOn.comp
          hγ.lipschitz.continuousOn (fun _ _ => Set.mem_univ _)).smul continuousOn_const))
    have hKcurv_comp : IsCompact K_curv := isCompact_Icc.image_of_continuousOn hKcurv_cont
    have hKcurv_sub : K_curv ⊆ S.P := fun _ ⟨τ, hτ, hq⟩ => hq ▸ hγ.maps_to τ hτ
    obtain ⟨δ_c, hδc_pos, hδc_ball⟩ := isCompact_exists_uniform_ball_subset hKcurv_comp
      ⟨mkSpacetimePt4 u_z (γ u_z), ⟨u_z, ⟨le_rfl, hlt_u.le⟩, rfl⟩⟩ S.hP_open hKcurv_sub
    let η₀ : ℝ := min (η / 2) (δ_c / 4)
    have hη₀_pos : 0 < η₀ := lt_min (half_pos hη) (by positivity)
    have hη_sub_pos : 0 < η - η₀ := by
      have : η₀ ≤ η / 2 := min_le_left _ _; linarith
    let M_push : ℝ := S.C_H + 1
    have hMpush_pos : 0 < M_push := by have := S.hC_H_pos; positivity
    let D_exp : ℝ := Real.exp (M_push * Δu) - 1
    have hDexp_pos : 0 < D_exp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hMpush_pos hΔu_pos))
    let c₀ : ℝ := η₀ / D_exp
    have hc₀_pos : 0 < c₀ := div_pos hη₀_pos hDexp_pos
    let δ_near : ℝ :=
      min (r_pP / 2)
        (min (δ_c / 4)
          (min (Δu / 4) ((c₀ * M_push * Δu) / (100 + 4 * S.C_H * Δu))))
    have hδnear_pos : 0 < δ_near := by
      have := S.hC_H_pos
      exact lt_min (half_pos hr_pP_pos)
        (lt_min (by positivity) (lt_min (by positivity) (div_pos (by positivity) (by positivity))))
    have hδnear_P : Metric.ball p δ_near ⊆ S.P :=
      (Metric.ball_subset_ball (le_trans (min_le_left _ _) (half_le_self hr_pP_pos.le))).trans hr_pP_ball
    refine ⟨δ_near, hδnear_pos, hδnear_P, fun p₁ hp₁ => ?_⟩
    let a_seg : ℝ := u_z - 1
    let b_seg : ℝ := u_p
    have hab_seg : a_seg < b_seg := by change u_z - 1 < u_p; linarith
    let u_c : ℝ → ℝ := fun τ =>
      τ - c₀ * (Real.exp (M_push * (u_p - τ)) - 1) + ((τ - u_z) / Δu) * (p₁ 0 - u_p)
    let x_c : ℝ → Vec3 := fun τ =>
      γ τ + ((τ - u_z) / Δu) • (spatialPart4 p₁ - x_p)
    let σ : ℝ → SpacetimePt4 := fun s =>
      if s ≤ u_z then
        mkSpacetimePt4 ((u_z - s) * (u_z - η) + (s - a_seg) * (u_z - η₀)) x_z
      else
        mkSpacetimePt4 (u_c s) (x_c s)
    have huc_uz : u_c u_z = u_z - η₀ := by
      dsimp only [u_c, c₀, D_exp, Δu]
      rw [div_mul_cancel₀ _ hDexp_pos.ne']; simp
    have hxc_uz : x_c u_z = x_z := by
      dsimp only [x_c]; rw [sub_self, zero_div, zero_smul, add_zero, hγ_z]
    have hσ_left : ∀ s ∈ Icc a_seg u_z,
        σ s = mkSpacetimePt4 ((u_z - s) * (u_z - η) + (s - a_seg) * (u_z - η₀)) x_z := by
      intro s hs; dsimp only [σ]; split_ifs with hle
      · rfl
      · exact False.elim (hle hs.2)
    have hσ_right : ∀ s ∈ Icc u_z b_seg, σ s = mkSpacetimePt4 (u_c s) (x_c s) := by
      intro s hs; dsimp only [σ]; split_ifs with hle
      · have heq : s = u_z := le_antisymm hle hs.1
        rw [heq, huc_uz, hxc_uz]
        dsimp only [a_seg]; congr 1; ring
      · rfl
    have hσ_start : σ a_seg = z_η := by
      rw [hσ_left a_seg ⟨le_rfl, by change u_z - 1 ≤ u_z; linarith⟩]
      dsimp only [a_seg, z_η, u_z, x_z]; congr 1; ring
    have hσ_end : σ b_seg = p₁ := by
      rw [hσ_right b_seg ⟨hlt_u.le, le_rfl⟩]
      dsimp only [b_seg, u_c, x_c, Δu, x_p]
      rw [sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero, sub_zero,
        div_self hΔu_pos.ne', one_mul, one_smul, hγ_p]
      have hu1 : u_p + (p₁ 0 - u_p) = p₁ 0 := by ring
      have hx1 : spatialPart4 p + (spatialPart4 p₁ - spatialPart4 p) = spatialPart4 p₁ := by abel
      rw [hu1, hx1]; exact mkSpacetimePt4_eta p₁
    have hp1_norm : ‖p₁ - p‖ < δ_near := by rwa [Metric.mem_ball, dist_eq_norm] at hp₁
    have hp1_u_d : |p₁ 0 - u_p| ≤ δ_near := by
      have h0 : |p₁ 0 - p 0| ≤ ‖p₁ - p‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p₁ - p) 0
      exact le_trans h0 hp1_norm.le
    have hp1_x_d : ‖spatialPart4 p₁ - x_p‖ ≤ δ_near := by
      have h1 : spatialPart4 p₁ - x_p = spatialPart4 (p₁ - p) :=
        (spatialPart4_sub_eq p₁ p).symm
      rw [h1]
      exact le_trans (spatialPart4_norm_le_self (p₁ - p)) hp1_norm.le
    have hσ_maps : ∀ s ∈ Icc a_seg b_seg, σ s ∈ S.P := by
      intro s hs
      by_cases hle : s ≤ u_z
      · rw [hσ_left s ⟨hs.1, hle⟩]
        refine hvert_down_P z hz_P _ ⟨?_, ?_⟩
        · change S.u_base < (u_z - s) * (u_z - η) + (s - (u_z - 1)) * (u_z - η₀)
          have hsa : u_z - 1 ≤ s := hs.1
          have hu_eta' : S.u_base < u_z - η := hu_eta
          nlinarith [hsa, hle, hu_eta', hη_sub_pos]
        · change (u_z - s) * (u_z - η) + (s - (u_z - 1)) * (u_z - η₀) ≤ u_z
          have hsa : u_z - 1 ≤ s := hs.1
          nlinarith [hsa, hle, hη₀_pos, hη]
      · have hge : u_z ≤ s := le_of_not_ge hle
        rw [hσ_right s ⟨hge, hs.2⟩]
        apply hδc_ball (mkSpacetimePt4 s (γ s)) ⟨s, ⟨hge, hs.2⟩, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 := mkSpacetimePt4_sub_norm_le_add (u_c s) s (x_c s) (γ s)
        have hsb : s ≤ u_p := hs.2
        have hratio : 0 ≤ (s - u_z) / Δu ∧ (s - u_z) / Δu ≤ 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hge) hΔu_pos.le,
           (div_le_one hΔu_pos).mpr (by change s - u_z ≤ u_p - u_z; linarith)⟩
        have hexp_part : 0 ≤ c₀ * (Real.exp (M_push * (u_p - s)) - 1) ∧
            c₀ * (Real.exp (M_push * (u_p - s)) - 1) ≤ η₀ := by
          have h0 : 0 ≤ Real.exp (M_push * (u_p - s)) - 1 :=
            sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hMpush_pos.le (sub_nonneg.mpr hsb)))
          have hhi : Real.exp (M_push * (u_p - s)) - 1 ≤ D_exp := by
            dsimp only [D_exp, Δu]
            exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hMpush_pos.le)) 1
          refine ⟨mul_nonneg hc₀_pos.le h0, ?_⟩
          calc c₀ * (Real.exp (M_push * (u_p - s)) - 1)
              ≤ c₀ * D_exp := mul_le_mul_of_nonneg_left hhi hc₀_pos.le
            _ = η₀ := div_mul_cancel₀ _ hDexp_pos.ne'
        have huc_d : |u_c s - s| ≤ η₀ + δ_near := by
          have hrew : u_c s - s =
              - (c₀ * (Real.exp (M_push * (u_p - s)) - 1)) + ((s - u_z) / Δu) * (p₁ 0 - u_p) := by
            dsimp only [u_c]; ring
          rw [hrew]
          have htr := abs_add_le (- (c₀ * (Real.exp (M_push * (u_p - s)) - 1)))
            (((s - u_z) / Δu) * (p₁ 0 - u_p))
          rw [abs_neg, abs_of_nonneg hexp_part.1, abs_mul, abs_of_nonneg hratio.1] at htr
          have hm : ((s - u_z) / Δu) * |p₁ 0 - u_p| ≤ 1 * δ_near :=
            mul_le_mul hratio.2 hp1_u_d (abs_nonneg _) zero_le_one
          linarith [hexp_part.2]
        have hxc_d : ‖x_c s - γ s‖ ≤ δ_near := by
          have hrew : x_c s - γ s = ((s - u_z) / Δu) • (spatialPart4 p₁ - x_p) := by
            dsimp only [x_c]; abel
          rw [hrew, norm_smul, Real.norm_of_nonneg hratio.1]
          exact le_trans (mul_le_mul hratio.2 hp1_x_d (norm_nonneg _) zero_le_one) (by simp)
        have hη₀_le : η₀ ≤ δ_c / 4 := min_le_right _ _
        have hδn_le : δ_near ≤ δ_c / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
    have huc_hd : ∀ τ : ℝ, HasDerivAt u_c
        (1 + c₀ * M_push * Real.exp (M_push * (u_p - τ)) + (p₁ 0 - u_p) / Δu) τ :=
      fun τ => hasDerivAt_uc_push u_z u_p Δu c₀ M_push (p₁ 0) τ
    have hex_lip_σ : ∃ C_σ : NNReal, LipschitzOnWith C_σ σ (Icc a_seg b_seg) := by
      let L_left : ℝ := η - η₀
      let L_right : ℝ := (1 + c₀ * M_push * Real.exp (M_push * Δu) + δ_near / Δu) + (2 + δ_near / Δu)
      let L_tot : ℝ := max L_left L_right + 1
      have hLtot_nn : 0 ≤ L_tot := by
        have h1 : 0 ≤ L_left := hη_sub_pos.le
        have h2 : L_left ≤ max L_left L_right := le_max_left L_left L_right
        change 0 ≤ max L_left L_right + 1; linarith
      have hleft_d : ∀ r₁ ∈ Icc a_seg u_z, ∀ r₂ ∈ Icc a_seg u_z,
          ‖σ r₁ - σ r₂‖ ≤ L_tot * |r₁ - r₂| := by
        intro r₁ hr₁ r₂ hr₂
        rw [hσ_left r₁ hr₁, hσ_left r₂ hr₂]
        have h1 := mkSpacetimePt4_sub_norm_le_add ((u_z - r₁) * (u_z - η) + (r₁ - a_seg) * (u_z - η₀))
          ((u_z - r₂) * (u_z - η) + (r₂ - a_seg) * (u_z - η₀)) x_z x_z
        rw [sub_self, norm_zero, add_zero] at h1
        have hrew : ((u_z - r₁) * (u_z - η) + (r₁ - a_seg) * (u_z - η₀)) -
            ((u_z - r₂) * (u_z - η) + (r₂ - a_seg) * (u_z - η₀)) = (η - η₀) * (r₁ - r₂) := by
          dsimp only [a_seg]; ring
        rw [hrew, abs_mul, abs_of_pos hη_sub_pos] at h1
        have hle : η - η₀ ≤ L_tot := by
          have : L_left ≤ max L_left L_right := le_max_left L_left L_right
          change L_left ≤ max L_left L_right + 1; linarith
        exact le_trans h1 (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
      have hright_d : ∀ r₁ ∈ Icc u_z b_seg, ∀ r₂ ∈ Icc u_z b_seg,
          ‖σ r₁ - σ r₂‖ ≤ L_tot * |r₁ - r₂| := by
        intro r₁ hr₁ r₂ hr₂
        rw [hσ_right r₁ hr₁, hσ_right r₂ hr₂]
        have h1 := mkSpacetimePt4_sub_norm_le_add (u_c r₁) (u_c r₂) (x_c r₁) (x_c r₂)
        have huc_sub : |u_c r₁ - u_c r₂| ≤
            (1 + c₀ * M_push * Real.exp (M_push * Δu) + δ_near / Δu) * |r₁ - r₂| := by
          have hm := (convex_Icc u_z b_seg).norm_image_sub_le_of_norm_deriv_le
            (C := 1 + c₀ * M_push * Real.exp (M_push * Δu) + δ_near / Δu)
            (fun τ _ => (huc_hd τ).differentiableAt)
            (fun τ hτ => by
              rw [(huc_hd τ).deriv, Real.norm_eq_abs]
              have hexp_le : Real.exp (M_push * (u_p - τ)) ≤ Real.exp (M_push * Δu) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  (by change u_p - τ ≤ u_p - u_z; linarith [hτ.1]) hMpush_pos.le)
              have hdiv_abs : |(p₁ 0 - u_p) / Δu| ≤ δ_near / Δu := by
                rw [abs_div, abs_of_pos hΔu_pos]
                exact div_le_div_of_nonneg_right hp1_u_d hΔu_pos.le
              have htr := abs_add_le (1 + c₀ * M_push * Real.exp (M_push * (u_p - τ))) ((p₁ 0 - u_p) / Δu)
              have hpos_p : 0 < 1 + c₀ * M_push * Real.exp (M_push * (u_p - τ)) := by
                have := Real.exp_pos (M_push * (u_p - τ))
                positivity
              rw [abs_of_pos hpos_p] at htr
              have hm_e : c₀ * M_push * Real.exp (M_push * (u_p - τ)) ≤
                  c₀ * M_push * Real.exp (M_push * Δu) :=
                mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hc₀_pos.le hMpush_pos.le)
              linarith only [htr, hm_e, hdiv_abs])
            hr₂ hr₁
          simpa [Real.norm_eq_abs] using hm
        have hxc_sub : ‖x_c r₁ - x_c r₂‖ ≤ (2 + δ_near / Δu) * |r₁ - r₂| := by
          have hrew : x_c r₁ - x_c r₂ =
              (γ r₁ - γ r₂) + ((r₁ - r₂) / Δu) • (spatialPart4 p₁ - x_p) := by
            dsimp only [x_c]
            have : (r₁ - u_z) / Δu - (r₂ - u_z) / Δu = (r₁ - r₂) / Δu := by ring
            rw [← this, sub_smul]; abel
          rw [hrew]
          have hγ_d : ‖γ r₁ - γ r₂‖ ≤ 2 * |r₁ - r₂| := by
            have h1' := hγ.lipschitz.dist_le_mul r₁ hr₁ r₂ hr₂
            rwa [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat] at h1'
          have htr := norm_add_le (γ r₁ - γ r₂) (((r₁ - r₂) / Δu) • (spatialPart4 p₁ - x_p))
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hΔu_pos] at htr
          have hm : (|r₁ - r₂| / Δu) * ‖spatialPart4 p₁ - x_p‖ ≤ (|r₁ - r₂| / Δu) * δ_near :=
            mul_le_mul_of_nonneg_left hp1_x_d (div_nonneg (abs_nonneg _) hΔu_pos.le)
          have heq_m : (|r₁ - r₂| / Δu) * δ_near = (δ_near / Δu) * |r₁ - r₂| := by ring
          linarith
        have hle : L_right ≤ L_tot := by
          have : L_right ≤ max L_left L_right := le_max_right L_left L_right
          change L_right ≤ max L_left L_right + 1; linarith
        have hsum_le : ((1 + c₀ * M_push * Real.exp (M_push * Δu) + δ_near / Δu) +
            (2 + δ_near / Δu)) * |r₁ - r₂| ≤ L_tot * |r₁ - r₂| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        have hadd_eq : (1 + c₀ * M_push * Real.exp (M_push * Δu) + δ_near / Δu) * |r₁ - r₂| +
            (2 + δ_near / Δu) * |r₁ - r₂| =
            ((1 + c₀ * M_push * Real.exp (M_push * Δu) + δ_near / Δu) + (2 + δ_near / Δu)) * |r₁ - r₂| := by
          ring
        linarith
      let C_nn : NNReal := ⟨L_tot, hLtot_nn⟩
      refine ⟨C_nn, LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_⟩
      change dist (σ r₁) (σ r₂) ≤ L_tot * dist r₁ r₂
      rw [dist_eq_norm, Real.dist_eq]
      have hord : ∀ s₁ s₂ : ℝ, a_seg ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b_seg →
          ‖σ s₁ - σ s₂‖ ≤ L_tot * (s₂ - s₁) := by
        intro s₁ s₂ hs1 hs12 hs2
        by_cases hs2_le : s₂ ≤ u_z
        · have h := hleft_d s₁ ⟨hs1, le_trans hs12 hs2_le⟩ s₂ ⟨le_trans hs1 hs12, hs2_le⟩
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs12)] at h
        · by_cases hs1_ge : u_z ≤ s₁
          · have h := hright_d s₁ ⟨hs1_ge, le_trans hs12 hs2⟩ s₂ ⟨le_trans hs1_ge hs12, hs2⟩
            rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs12)] at h
          · have hs1_le : s₁ ≤ u_z := le_of_not_ge hs1_ge
            have hs2_ge : u_z ≤ s₂ := le_of_not_ge hs2_le
            have hd1 := hleft_d s₁ ⟨hs1, hs1_le⟩ u_z ⟨by change u_z - 1 ≤ u_z; linarith, le_rfl⟩
            have hd2 := hright_d u_z ⟨le_rfl, hlt_u.le⟩ s₂ ⟨hs2_ge, hs2⟩
            rw [abs_sub_comm s₁ u_z, abs_of_nonneg (sub_nonneg.mpr hs1_le)] at hd1
            rw [abs_sub_comm u_z s₂, abs_of_nonneg (sub_nonneg.mpr hs2_ge)] at hd2
            have htr := norm_add_le (σ s₁ - σ u_z) (σ u_z - σ s₂)
            have heq : (σ s₁ - σ u_z) + (σ u_z - σ s₂) = σ s₁ - σ s₂ := by abel
            rw [heq] at htr
            linarith
      rcases le_total r₁ r₂ with hle | hge
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hord r₁ r₂ hr₁.1 hle hr₂.2
      · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hge)]
        exact hord r₂ r₁ hr₂.1 hge hr₁.2
    obtain ⟨hγ_diff_ae, _⟩ := lipschitzOnWith_vec3_ftc hlt_u.le hγ.lipschitz
    have hne_uz : ∀ᵐ s : ℝ ∂volume, s ≠ u_z := by simp [ae_iff, measure_singleton]
    refine ⟨a_seg, b_seg, σ, hab_seg, ⟨hab_seg.le, hσ_maps, hex_lip_σ, ?_⟩, hσ_start, hσ_end⟩
    filter_upwards [hγ_diff_ae, hγ.ae_spatial_speed, hne_uz] with s hγd hsp_γ hne hs_ioo
    dsimp only
    rw [hsync_quad_expand (σ s) (hσ_maps s (Ioo_subset_Icc_self hs_ioo))]
    rcases lt_trichotomy s u_z with hlt_s | heq_s | hgt_s
    · have hev : ∀ μ : Fin 4,
          (fun r : ℝ => σ r μ) =ᶠ[nhds s]
          fun r : ℝ => (mkSpacetimePt4 ((u_z - r) * (u_z - η) + (r - a_seg) * (u_z - η₀)) x_z) μ := by
        intro μ
        filter_upwards [Ioo_mem_nhds hs_ioo.1 hlt_s] with r hr
        rw [hσ_left r ⟨hr.1.le, hr.2.le⟩]
      have hd0 : deriv (fun r => σ r 0) s = η - η₀ := by
        rw [(hev 0).deriv_eq]
        have hfn : (fun r : ℝ => (mkSpacetimePt4 ((u_z - r) * (u_z - η) + (r - a_seg) * (u_z - η₀)) x_z) 0) =
            fun r : ℝ => ((u_z - η) * u_z - a_seg * (u_z - η₀)) + r * (η - η₀) := by
          ext r; change (u_z - r) * (u_z - η) + (r - a_seg) * (u_z - η₀) = _
          dsimp only [a_seg]; ring
        rw [hfn]
        have hd : HasDerivAt
            (fun r : ℝ => ((u_z - η) * u_z - a_seg * (u_z - η₀)) + r * (η - η₀))
            (0 + (1 : ℝ) * (η - η₀)) s :=
          (hasDerivAt_const s _).add ((hasDerivAt_id s).mul_const (η - η₀))
        rw [hd.deriv]; ring
      have hdi : ∀ i : Fin 3, deriv (fun r => σ r (spatialIdx4 i)) s = 0 := by
        intro i
        rw [(hev (spatialIdx4 i)).deriv_eq]
        have hfn : (fun r : ℝ =>
            (mkSpacetimePt4 ((u_z - r) * (u_z - η) + (r - a_seg) * (u_z - η₀)) x_z) (spatialIdx4 i)) =
            fun _ => x_z i := by ext r; rfl
        rw [hfn]; simp
      simp_rw [hd0, hdi]
      have hzero : (fun _ : Fin 3 => (0 : ℝ)) = 0 := rfl
      rw [hzero, zero_dotProduct, add_zero]
      exact ⟨by nlinarith [sq_nonneg (η - η₀)], hη_sub_pos⟩
    · exact False.elim (hne heq_s)
    · have hs_sub : s ∈ Ioo u_z u_p := ⟨hgt_s, hs_ioo.2⟩
      have hev : ∀ μ : Fin 4,
          (fun r : ℝ => σ r μ) =ᶠ[nhds s]
          fun r : ℝ => (mkSpacetimePt4 (u_c r) (x_c r)) μ := by
        intro μ
        filter_upwards [Ioo_mem_nhds hgt_s hs_ioo.2] with r hr
        rw [hσ_right r ⟨hr.1.le, hr.2.le⟩]
      have hd0 : deriv (fun r => σ r 0) s =
          1 + c₀ * M_push * Real.exp (M_push * (u_p - s)) + (p₁ 0 - u_p) / Δu := by
        rw [(hev 0).deriv_eq]
        have hfn : (fun r : ℝ => (mkSpacetimePt4 (u_c r) (x_c r)) 0) = u_c := by
          ext r; exact mkSpacetimePt4_zero (u_c r) (x_c r)
        rw [hfn]
        exact (huc_hd s).deriv
      let w₀ : Fin 3 → ℝ := fun i => deriv (fun r => γ r i) s
      let Δw : Fin 3 → ℝ := fun i => (spatialPart4 p₁ i - x_p i) / Δu
      have hdi : ∀ i : Fin 3, deriv (fun r => σ r (spatialIdx4 i)) s = w₀ i + Δw i := by
        intro i
        rw [(hev (spatialIdx4 i)).deriv_eq]
        have hfn : (fun r : ℝ => (mkSpacetimePt4 (u_c r) (x_c r)) (spatialIdx4 i)) =
            fun r : ℝ => γ r i + ((r - u_z) / Δu) * (spatialPart4 p₁ i - x_p i) := by
          ext r
          have hsp_app : (mkSpacetimePt4 (u_c r) (x_c r)) (spatialIdx4 i) =
              spatialPart4 (mkSpacetimePt4 (u_c r) (x_c r)) i := rfl
          rw [hsp_app, spatialPart4_mkSpacetimePt4]; rfl
        rw [hfn]
        have hd_lin : HasDerivAt (fun r : ℝ => ((r - u_z) / Δu) * (spatialPart4 p₁ i - x_p i))
            (Δw i) s := by
          have ha : HasDerivAt (fun r : ℝ => ((r - u_z) / Δu) * (spatialPart4 p₁ i - x_p i))
              (Δu⁻¹ * (spatialPart4 p₁ i - x_p i)) s := by
            simpa using (((hasDerivAt_id s).sub_const u_z).div_const Δu).mul_const (spatialPart4 p₁ i - x_p i)
          have hval : Δu⁻¹ * (spatialPart4 p₁ i - x_p i) = Δw i := by
            dsimp only [Δw]; ring
          rwa [hval] at ha
        exact ((hγd hs_sub).2 i |>.1.hasDerivAt.add hd_lin).deriv
      simp_rw [hd0, hdi]
      have hδn_div : δ_near / Δu ≤ 1 / 4 := by
        have : δ_near ≤ Δu / 4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        exact (div_le_iff₀ hΔu_pos).mpr (by linarith)
      have hδn_small : (100 + 4 * S.C_H * Δu) * (δ_near / Δu) ≤ c₀ * M_push := by
        have h1 : δ_near ≤ (c₀ * M_push * Δu) / (100 + 4 * S.C_H * Δu) :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        have hden : 0 < 100 + 4 * S.C_H * Δu := by have := S.hC_H_pos; positivity
        have hm := mul_le_mul_of_nonneg_left h1 hden.le
        rw [mul_div_cancel₀ _ hden.ne'] at hm
        have hdiv := (div_le_iff₀ hΔu_pos).mpr hm
        have hrew_d : (100 + 4 * S.C_H * Δu) * δ_near / Δu =
            (100 + 4 * S.C_H * Δu) * (δ_near / Δu) := by ring
        linarith only [hrew_d, hdiv]
      have hu_err : |(p₁ 0 - u_p) / Δu| ≤ δ_near / Δu := by
        rw [abs_div, abs_of_pos hΔu_pos]; exact div_le_div_of_nonneg_right hp1_u_d hΔu_pos.le
      have hΔw_abs : ∀ i : Fin 3, |Δw i| ≤ δ_near / Δu := by
        intro i
        dsimp only [Δw]
        rw [abs_div, abs_of_pos hΔu_pos]
        have hi : |spatialPart4 p₁ i - x_p i| ≤ ‖spatialPart4 p₁ - x_p‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (spatialPart4 p₁ - x_p) i
        exact div_le_div_of_nonneg_right (le_trans hi hp1_x_d) hΔu_pos.le
      have hexp_ge1 : 1 ≤ Real.exp (M_push * (u_p - s)) :=
        Real.one_le_exp (mul_nonneg hMpush_pos.le (sub_nonneg.mpr hs_sub.2.le))
      have hv0_pos : 0 < 1 + c₀ * M_push * Real.exp (M_push * (u_p - s)) + (p₁ 0 - u_p) / Δu := by
        have h1 := (abs_le.mp hu_err).1
        have h2 : 0 < c₀ * M_push * Real.exp (M_push * (u_p - s)) :=
          mul_pos (mul_pos hc₀_pos hMpush_pos) (Real.exp_pos _)
        linarith only [h1, h2, hδn_div]
      refine ⟨?_, hv0_pos⟩
      have hσs_eq : σ s = mkSpacetimePt4 (u_c s) (x_c s) :=
        hσ_right s (Ioo_subset_Icc_self hs_sub)
      have hγs_P : mkSpacetimePt4 s (γ s) ∈ S.P := hγ.maps_to s (Ioo_subset_Icc_self hs_sub)
      let w₀_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm w₀
      have hw0_sq : ‖w₀_euc‖ ^ 2 ≤ 100 / 99 := by
        obtain ⟨_, hwb, _⟩ := sync_near_mink_spatial_bounds
          (T.hg_sync_sync _ (S.hP_sub_sync hγs_P)) (T.hg_sync_near_mink _ (S.hP_sub_sync hγs_P))
        have hsp1 : dotProduct (fun i => w₀_euc i)
            ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 s (γ s))).mulVec (fun i => w₀_euc i)) ≤ 1 :=
          hsp_γ hs_sub
        have hle1 := le_trans (hwb w₀_euc).1 hsp1
        linarith only [hle1]
      have hw0_abs : ∀ i : Fin 3, |w₀ i| ≤ 2 := fun i => by
        have hi : |w₀_euc i| ≤ ‖w₀_euc‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w₀_euc i
        change |w₀ i| ≤ ‖w₀_euc‖ at hi
        have h2 : ‖w₀_euc‖ ≤ 2 :=
          (abs_le_of_sq_le_sq' (by linarith only [hw0_sq] : ‖w₀_euc‖ ^ 2 ≤ (2 : ℝ) ^ 2) (by norm_num)).2
        exact le_trans hi h2
      let H_σ := admSpatialBlock4 T.g_sync (σ s)
      have hHσ_bd : ∀ i j : Fin 3, |H_σ i j| ≤ 2 := by
        intro i j
        have hn := T.hg_sync_near_mink (σ s) (S.hP_sub_sync (hσ_maps s (Ioo_subset_Icc_self hs_ioo)))
        dsimp only [matL1Norm4] at hn
        have h1a : |(T.g_sync (σ s) - etaMat4) (spatialIdx4 i) (spatialIdx4 j)| ≤
            ∑ ν : Fin 4, |(T.g_sync (σ s) - etaMat4) (spatialIdx4 i) ν| :=
          Finset.single_le_sum
            (f := fun ν : Fin 4 => |(T.g_sync (σ s) - etaMat4) (spatialIdx4 i) ν|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (spatialIdx4 j))
        have h1b : (∑ ν : Fin 4, |(T.g_sync (σ s) - etaMat4) (spatialIdx4 i) ν|) ≤
            ∑ μ : Fin 4, ∑ ν : Fin 4, |(T.g_sync (σ s) - etaMat4) μ ν| :=
          Finset.single_le_sum
            (f := fun μ : Fin 4 => ∑ ν : Fin 4, |(T.g_sync (σ s) - etaMat4) μ ν|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ (spatialIdx4 i))
        have h1 : |(T.g_sync (σ s) - etaMat4) (spatialIdx4 i) (spatialIdx4 j)| ≤
            ∑ μ : Fin 4, ∑ ν : Fin 4, |(T.g_sync (σ s) - etaMat4) μ ν| :=
          le_trans h1a h1b
        have hdiff_le : |H_σ i j - etaMat4 (spatialIdx4 i) (spatialIdx4 j)| ≤ 1 / 100 :=
          le_trans h1 hn
        have heta_bd : |etaMat4 (spatialIdx4 i) (spatialIdx4 j)| ≤ 1 := by
          fin_cases i <;> fin_cases j <;> norm_num [etaMat4, minkowskiMetric4, spatialIdx4]
        have htr := abs_add_le (H_σ i j - etaMat4 (spatialIdx4 i) (spatialIdx4 j))
          (etaMat4 (spatialIdx4 i) (spatialIdx4 j))
        rw [sub_add_cancel] at htr
        linarith only [htr, hdiff_le, heta_bd]
      have hpert_Δw : dotProduct (fun i => w₀ i + Δw i) (H_σ.mulVec (fun i => w₀ i + Δw i)) -
          dotProduct w₀ (H_σ.mulVec w₀) ≤ 81 * (δ_near / Δu) := by
        have hexp_d : dotProduct (fun i => w₀ i + Δw i) (H_σ.mulVec (fun i => w₀ i + Δw i)) -
            dotProduct w₀ (H_σ.mulVec w₀) =
            ∑ i : Fin 3, ∑ j : Fin 3, H_σ i j * (w₀ i * Δw j + Δw i * w₀ j + Δw i * Δw j) := by
          dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_three]; ring
        rw [hexp_d]
        calc ∑ i : Fin 3, ∑ j : Fin 3, H_σ i j * (w₀ i * Δw j + Δw i * w₀ j + Δw i * Δw j)
            ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 2 * ((9 / 2 : ℝ) * (δ_near / Δu)) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have h1 := le_abs_self (H_σ i j * (w₀ i * Δw j + Δw i * w₀ j + Δw i * Δw j))
              rw [abs_mul] at h1
              have hterm : |w₀ i * Δw j + Δw i * w₀ j + Δw i * Δw j| ≤ (9 / 2 : ℝ) * (δ_near / Δu) := by
                have ht1 := abs_add_le (w₀ i * Δw j + Δw i * w₀ j) (Δw i * Δw j)
                have ht2 := abs_add_le (w₀ i * Δw j) (Δw i * w₀ j)
                rw [abs_mul, abs_mul] at ht2
                rw [abs_mul] at ht1
                have hm1 : |w₀ i| * |Δw j| ≤ 2 * (δ_near / Δu) :=
                  mul_le_mul (hw0_abs i) (hΔw_abs j) (abs_nonneg _) (by norm_num)
                have hm2 : |Δw i| * |w₀ j| ≤ (δ_near / Δu) * 2 :=
                  mul_le_mul (hΔw_abs i) (hw0_abs j) (abs_nonneg _) (div_nonneg hδnear_pos.le hΔu_pos.le)
                have hm3 : |Δw i| * |Δw j| ≤ (1 / 4 : ℝ) * (δ_near / Δu) :=
                  mul_le_mul (le_trans (hΔw_abs i) hδn_div) (hΔw_abs j) (abs_nonneg _) (by norm_num)
                have hrat0 : 0 ≤ δ_near / Δu := div_nonneg hδnear_pos.le hΔu_pos.le
                linarith only [ht1, ht2, hm1, hm2, hm3, hrat0]
              exact le_trans h1 (mul_le_mul (hHσ_bd i j) hterm (abs_nonneg _) (by norm_num))
          _ = 81 * (δ_near / Δu) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hw0_sum_le4 : ∑ i : Fin 3, (w₀ i) ^ 2 ≤ 4 := by
        have h1 : ‖w₀_euc‖ ^ 2 = ∑ i : Fin 3, (w₀ i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
        rw [← h1]; linarith only [hw0_sq]
      have hdiff_Hσ := S.hH_quad_lip (σ s) (S.hP_sub_Khalf (hσ_maps s (Ioo_subset_Icc_self hs_ioo)))
        (mkSpacetimePt4 s (γ s)) (S.hP_sub_Khalf hγs_P) w₀ hw0_sum_le4
      have hnorm_σ_diff : ‖σ s - mkSpacetimePt4 s (γ s)‖ ≤
          c₀ * Real.exp (M_push * (u_p - s)) + 2 * δ_near := by
        rw [hσs_eq]
        have h1 := mkSpacetimePt4_sub_norm_le_add (u_c s) s (x_c s) (γ s)
        have hratio : 0 ≤ (s - u_z) / Δu ∧ (s - u_z) / Δu ≤ 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hs_sub.1.le) hΔu_pos.le,
           (div_le_one hΔu_pos).mpr (by change s - u_z ≤ u_p - u_z; linarith only [hs_sub.2])⟩
        have huc_le : |u_c s - s| ≤ c₀ * Real.exp (M_push * (u_p - s)) + δ_near := by
          have hrew : u_c s - s =
              - (c₀ * (Real.exp (M_push * (u_p - s)) - 1)) + ((s - u_z) / Δu) * (p₁ 0 - u_p) := by
            dsimp only [u_c]; ring
          rw [hrew]
          have htr := abs_add_le (- (c₀ * (Real.exp (M_push * (u_p - s)) - 1)))
            (((s - u_z) / Δu) * (p₁ 0 - u_p))
          have h0 : 0 ≤ Real.exp (M_push * (u_p - s)) - 1 := by linarith only [hexp_ge1]
          rw [abs_neg, abs_of_nonneg (mul_nonneg hc₀_pos.le h0), abs_mul, abs_of_nonneg hratio.1] at htr
          have hm : ((s - u_z) / Δu) * |p₁ 0 - u_p| ≤ 1 * δ_near :=
            mul_le_mul hratio.2 hp1_u_d (abs_nonneg _) zero_le_one
          have hsub_c0 : c₀ * (Real.exp (M_push * (u_p - s)) - 1) ≤ c₀ * Real.exp (M_push * (u_p - s)) := by
            linarith only [hc₀_pos]
          linarith only [htr, hm, hsub_c0]
        have hxc_le : ‖x_c s - γ s‖ ≤ δ_near := by
          have hrew : x_c s - γ s = ((s - u_z) / Δu) • (spatialPart4 p₁ - x_p) := by
            dsimp only [x_c]; abel
          rw [hrew, norm_smul, Real.norm_of_nonneg hratio.1]
          exact le_trans (mul_le_mul hratio.2 hp1_x_d (norm_nonneg _) zero_le_one) (by simp)
        linarith only [h1, huc_le, hxc_le]
      have hw_tot_H : dotProduct (fun i => w₀ i + Δw i) (H_σ.mulVec (fun i => w₀ i + Δw i)) ≤
          1 + S.C_H * c₀ * Real.exp (M_push * (u_p - s)) + 2 * S.C_H * δ_near + 81 * (δ_near / Δu) := by
        have hm := mul_le_mul_of_nonneg_left hnorm_σ_diff S.hC_H_pos.le
        have hsp_w0 : dotProduct w₀ ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 s (γ s))).mulVec w₀) ≤ 1 :=
          hsp_γ hs_sub
        have hHσ_def : dotProduct w₀ ((admSpatialBlock4 T.g_sync (σ s)).mulVec w₀) =
            dotProduct w₀ (H_σ.mulVec w₀) := rfl
        rw [hHσ_def] at hdiff_Hσ
        have hdiff_hi := (abs_le.mp hdiff_Hσ).2
        have hm_exp : S.C_H * (c₀ * Real.exp (M_push * (u_p - s)) + 2 * δ_near) =
            S.C_H * c₀ * Real.exp (M_push * (u_p - s)) + 2 * S.C_H * δ_near := by ring
        linarith only [hdiff_hi, hm, hm_exp, hsp_w0, hpert_Δw]
      have hv0_sq_ge : (1 + c₀ * M_push * Real.exp (M_push * (u_p - s)) + (p₁ 0 - u_p) / Δu) ^ 2 ≥
          1 + 2 * (c₀ * M_push * Real.exp (M_push * (u_p - s)) - δ_near / Δu) := by
        let y := c₀ * M_push * Real.exp (M_push * (u_p - s)) + (p₁ 0 - u_p) / Δu
        have hy_ge : c₀ * M_push * Real.exp (M_push * (u_p - s)) - δ_near / Δu ≤ y := by
          have hu_lo := (abs_le.mp hu_err).1
          change _ ≤ c₀ * M_push * Real.exp (M_push * (u_p - s)) + (p₁ 0 - u_p) / Δu
          linarith only [hu_lo]
        have h1y : (1 + c₀ * M_push * Real.exp (M_push * (u_p - s)) + (p₁ 0 - u_p) / Δu) ^ 2 =
            1 + 2 * y + y ^ 2 := by dsimp only [y]; ring
        have hy2_nn : 0 ≤ y ^ 2 := sq_nonneg y
        linarith only [hy2_nn, hy_ge, h1y]
      have hδn_eq : 2 * S.C_H * δ_near = (2 * S.C_H * Δu) * (δ_near / Δu) := by
        field_simp [hΔu_pos.ne']
      have h_exp_c0 : c₀ * M_push ≤ c₀ * M_push * Real.exp (M_push * (u_p - s)) :=
        le_mul_of_one_le_right (mul_nonneg hc₀_pos.le hMpush_pos.le) hexp_ge1
      have h_expand_push : 2 * (c₀ * M_push * Real.exp (M_push * (u_p - s))) =
          S.C_H * c₀ * Real.exp (M_push * (u_p - s)) +
          S.C_H * c₀ * Real.exp (M_push * (u_p - s)) +
          2 * (c₀ * Real.exp (M_push * (u_p - s))) := by
        dsimp only [M_push]; ring
      have h_c0M : c₀ * M_push * Real.exp (M_push * (u_p - s)) =
          S.C_H * c₀ * Real.exp (M_push * (u_p - s)) + c₀ * Real.exp (M_push * (u_p - s)) := by
        dsimp only [M_push]; ring
      have h_cH_nn : 0 ≤ S.C_H * c₀ * Real.exp (M_push * (u_p - s)) :=
        mul_nonneg (mul_nonneg S.hC_H_pos.le hc₀_pos.le) (Real.exp_pos _).le
      have h_c0_nn : 0 ≤ c₀ * Real.exp (M_push * (u_p - s)) :=
        mul_nonneg hc₀_pos.le (Real.exp_pos _).le
      have h_rat_nn : 0 ≤ δ_near / Δu := div_nonneg hδnear_pos.le hΔu_pos.le
      have h_rat_CH_nn : 0 ≤ (S.C_H * Δu) * (δ_near / Δu) :=
        mul_nonneg (mul_nonneg S.hC_H_pos.le hΔu_pos.le) h_rat_nn
      have h_comb : (83 + 2 * S.C_H * Δu) * (δ_near / Δu) ≤
          (100 + 4 * S.C_H * Δu) * (δ_near / Δu) := by
        have hrew1 : (100 + 4 * S.C_H * Δu) * (δ_near / Δu) -
            (83 + 2 * S.C_H * Δu) * (δ_near / Δu) =
            17 * (δ_near / Δu) + 2 * ((S.C_H * Δu) * (δ_near / Δu)) := by ring
        linarith only [hrew1, h_rat_nn, h_rat_CH_nn]
      linarith only [hw_tot_H, hv0_sq_ge, hδn_small, hδn_eq, h_exp_c0,
        h_expand_push, h_c0M, h_cH_nn, h_c0_nn, h_comb]

private lemma thickenedSyncSetup_late_cone {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncSetup4 dev R Λ Φ W A D T) :
    ∀ U₀ ∈ nhds (0 : SpacetimePt4),
      ∃ a > 0, a ≤ R ∧
        ∀ q ∈ fullOpenCone4 a,
          ∃ z ∈ S.P_old ∩ U₀, D.tipToConeMap z = q := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  intro U₀ hU₀
  have hPU_nhds : S.P ∩ U₀ ∈ nhds (0 : SpacetimePt4) :=
    Filter.inter_mem (S.hP_open.mem_nhds S.htip_mem_P) hU₀
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hPU_nhds
  obtain ⟨a_cone, ha_cone_pos, ha_cone_le_Aa, ha_cone_le_R, hcov_cone⟩ := D.hlate_cone_cov
  obtain ⟨_, hE_left, _, _, _⟩ := patchGlobalInv4_smooth_and_fderiv_bounds dev hR hΛ W A
  obtain ⟨y_tip', _, _, hEinv_shrink, _, hy_tip_uniq, _⟩ :=
    patchGlobalInv4_unique_interior_tip dev hR hΛ W A
  have hy_tip_eq : D.y_tip = y_tip' := by
    apply hy_tip_uniq D.y_tip D.hy_tip
    have hray := D.htip_ray_tend0
    have hfn : (fun s : ℝ => patchPos4 A.Z (s, D.y_tip)) =
        (fun u : ℝ => D.tipToConeMap (mkSpacetimePt4 u 0)) ∘ (fun s : ℝ => s - D.s_tip) := by
      funext s; dsimp only [Function.comp_def]
      rw [D.htipToCone_def, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, map_zero, add_zero]
      exact congrArg (patchPos4 A.Z) (Prod.ext (by ring) rfl)
    rw [hfn, ← D.hs_tip_eq]
    have hsub_t : Tendsto (fun s : ℝ => s - D.s_tip) (𝓝[<] D.s_tip) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun s : ℝ => s - D.s_tip) (nhds D.s_tip) (nhds (D.s_tip - D.s_tip)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_Iio] at hs ⊢; linarith
    exact hray.comp hsub_t
  have hs_tip_eq' : D.s_tip = patchStopTime R A.𝒟_open A.Z y_tip' := by
    rw [D.hs_tip_eq, hy_tip_eq]
  obtain ⟨_, _, _, htriad_bd⟩ := tipTriadMatrix3_props hΛ D.hH_tip_pos D.hH_tip_spec
  have hsqrtΛ_pos : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ_pos
  let C_sh : ℝ := 15 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000)
  have hCsh_pos : 0 < C_sh := by
    have hC_pos : 0 < A.C_boot := lt_of_lt_of_le zero_lt_one A.hC_boot
    have hrp : 0 < R ^ ((1 : ℝ) / 10000) := Real.rpow_pos_of_pos hR _
    positivity
  let M_tot : ℝ := (1 + 2 * Real.sqrt Λ) * C_sh
  have hMtot_pos : 0 < M_tot := by positivity
  let a_raw : ℝ := (r₀ / (2 * M_tot)) ^ ((10000 : ℝ) / 9999)
  have haraw_pos : 0 < a_raw := Real.rpow_pos_of_pos (div_pos hr₀_pos (by positivity)) _
  let a : ℝ := min a_cone a_raw
  have ha_pos : 0 < a := lt_min ha_cone_pos haraw_pos
  refine ⟨a, ha_pos, le_trans (min_le_left _ _) ha_cone_le_R, fun q hq => ?_⟩
  have hq_ac : q ∈ fullOpenCone4 a_cone :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hq.1, hq.2.1, hq.2.2⟩
  have hq_Aa : q ∈ fullOpenCone4 A.a :=
    ⟨lt_of_le_of_lt (neg_le_neg ha_cone_le_Aa) hq_ac.1, hq.2.1, hq.2.2⟩
  obtain ⟨z, hz_sub, hzq⟩ := hcov_cone hq_ac
  have hz_def : - D.r_u < z 0 ∧ z 0 < D.L_trans (spatialPart4 z) ∧
      spatialPart4 z ∈ Metric.ball (0 : Vec3) D.r_x := by
    rwa [D.hU_sub_def] at hz_sub
  let p_sy : ℝ × Vec3 := (D.s_tip + z 0, D.y_tip + tipTriadCLM3 D.H_tip (spatialPart4 z))
  have hp_full : p_sy ∈ patchFullDomain R A.a A.𝒟_open A.Z := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [p_sy]; linarith [hz_def.1, D.hru_le_stip4, D.hs_tip_pos]
    · dsimp only [p_sy]
      apply D.hy_in_ball_a
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_lt : ‖spatialPart4 z‖ < D.r_x := by
        simpa [Metric.mem_ball, dist_zero_right] using hz_def.2.2
      linarith [D.hrx_pos]
    · dsimp only [p_sy]
      have hL_eq := D.hL_trans_def (spatialPart4 z)
      linarith [hz_def.2.1, hL_eq]
  have hE_eq : patchGlobalInv4 R A.a A.𝒟_open A.Z q = p_sy := by
    rw [← hzq, D.htipToCone_def]
    exact hE_left p_sy hp_full
  have hshrink := hEinv_shrink q hq_Aa
  rw [hE_eq, ← hy_tip_eq, ← D.hs_tip_eq] at hshrink
  have hu_abs : |z 0| ≤ ‖p_sy - (D.s_tip, D.y_tip)‖ := by
    have h1 : (p_sy - (D.s_tip, D.y_tip)).1 = z 0 := by dsimp only [p_sy]; simp
    rw [← h1, ← Real.norm_eq_abs, Prod.norm_def]
    exact le_max_left _ _
  have hQx_norm : ‖tipTriadCLM3 D.H_tip (spatialPart4 z)‖ ≤ ‖p_sy - (D.s_tip, D.y_tip)‖ := by
    have h2 : (p_sy - (D.s_tip, D.y_tip)).2 = tipTriadCLM3 D.H_tip (spatialPart4 z) := by
      dsimp only [p_sy]; simp
    rw [← h2, Prod.norm_def]
    exact le_max_right _ _
  have hx_norm : ‖spatialPart4 z‖ ≤ 2 * Real.sqrt Λ * ‖p_sy - (D.s_tip, D.y_tip)‖ := by
    have htr := (htriad_bd (spatialPart4 z)).1
    have hm := mul_le_mul_of_nonneg_left (le_trans htr hQx_norm) (by positivity : 0 ≤ 2 * Real.sqrt Λ)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hm
  have hz_norm_le : ‖z‖ ≤ M_tot * (- q 0) ^ ((9999 : ℝ) / 10000) := by
    rw [← mkSpacetimePt4_eta z]
    calc ‖mkSpacetimePt4 (z 0) (spatialPart4 z)‖
        ≤ |z 0| + ‖spatialPart4 z‖ := mkSpacetimePt4_norm_le_add (z 0) (spatialPart4 z)
      _ ≤ (1 + 2 * Real.sqrt Λ) * ‖p_sy - (D.s_tip, D.y_tip)‖ := by linarith
      _ ≤ (1 + 2 * Real.sqrt Λ) * (C_sh * (- q 0) ^ ((9999 : ℝ) / 10000)) :=
          mul_le_mul_of_nonneg_left hshrink (by positivity)
      _ = M_tot * (- q 0) ^ ((9999 : ℝ) / 10000) := by dsimp only [M_tot]; ring
  have hq0_pos : 0 < - q 0 := neg_pos.mpr hq.2.1
  have hq0_lt : - q 0 < a_raw := lt_of_lt_of_le (neg_lt.mp hq.1) (min_le_right _ _)
  have hrpow_lt : (- q 0) ^ ((9999 : ℝ) / 10000) < r₀ / (2 * M_tot) := by
    have h1 := Real.rpow_lt_rpow hq0_pos.le hq0_lt (by norm_num : (0 : ℝ) < 9999 / 10000)
    dsimp only [a_raw] at h1
    rw [← Real.rpow_mul (by positivity : 0 ≤ r₀ / (2 * M_tot)),
      show ((10000 : ℝ) / 9999) * (9999 / 10000) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hz_lt_r0 : ‖z‖ < r₀ := by
    have hm : M_tot * (- q 0) ^ ((9999 : ℝ) / 10000) < M_tot * (r₀ / (2 * M_tot)) :=
      mul_lt_mul_of_pos_left hrpow_lt hMtot_pos
    have heq : M_tot * (r₀ / (2 * M_tot)) = r₀ / 2 := by field_simp [hMtot_pos.ne']
    linarith
  have hz_PU : z ∈ S.P ∩ U₀ := hr₀_ball (by rwa [Metric.mem_ball, dist_zero_right])
  have hz_Pold : z ∈ S.P_old := by
    rw [S.hP_old_def]; exact ⟨hz_PU.1, hz_def.2.1⟩
  exact ⟨z, ⟨hz_Pold, hz_PU.2⟩, hzq⟩

/-- **Construction of the Thickened Synchronous Patch (`exists_thickenedSyncPatchData4`)**. -/
theorem exists_thickenedSyncPatchData4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    (T : SynchronousTipVacuumData4 dev R Λ Φ W A D) :
    Nonempty (ThickenedSyncPatchData4 dev R Λ Φ W A D T) := by
  obtain ⟨S⟩ := exists_thickenedSyncSetup4 dev hΛ W A D T
  obtain ⟨hpast_P_quant, hvert_down_P, hpast_P_old, hgraph_exit_on_causal⟩ :=
    thickenedSyncSetup_past_barriers hΛ S
  obtain ⟨htruncPast_sub_P, htruncPast_vert, htruncPast_compact, htruncPast_usc⟩ :=
    thickenedSyncSetup_truncPast_props hΛ S
  have hsync_pushup := thickenedSyncSetup_sync_pushup hΛ S
  have hlate_cone_in_P_old := thickenedSyncSetup_late_cone hR hΛ S
  exact ⟨{
    r_base := S.r_base
    u_base := S.u_base
    u_slice := S.u_slice
    C_H := S.C_H
    hr_base_pos := S.hr_base_pos
    hr_base_le := le_of_eq S.hr_base_def
    hu_base_lt_slice := S.hu_base_lt_slice
    hu_slice_neg := S.hu_slice_neg
    hu_base_ge := S.hu_base_ge
    hC_H_pos := S.hC_H_pos
    F_top := S.F_top
    hF_top_cont := S.hF_top_cont
    P := S.P
    hP_def := S.hP_def
    hP_open := S.hP_open
    hP_sub_sync := S.hP_sub_sync
    hP_u_lt := S.hP_u_lt
    htip_mem_P := S.htip_mem_P
    P_old := S.P_old
    hP_old_def := S.hP_old_def
    hP_old_open := S.hP_old_open
    hP_old_sub_P := fun _ hz => by rw [S.hP_old_def] at hz; exact hz.1
    hP_old_sub_tip := S.hP_old_sub_tip
    hlow_in_P_old := S.hlow_in_P_old
    hpast_P_quant := hpast_P_quant
    hvert_down_P := hvert_down_P
    hpast_P_old := hpast_P_old
    hgraph_exit_on_causal := hgraph_exit_on_causal
    truncSyncPast4 := thickenedSyncTruncPast4 S
    htruncPast_def := fun _ => rfl
    htruncPast_compact := htruncPast_compact
    htruncPast_sub_P := htruncPast_sub_P
    htruncPast_vert := htruncPast_vert
    htruncPast_usc := htruncPast_usc
    hsync_pushup := hsync_pushup
    hlate_cone_in_P_old := hlate_cone_in_P_old
  }⟩

end TruthMines.VacuumShrinkingEndContinuation
end
