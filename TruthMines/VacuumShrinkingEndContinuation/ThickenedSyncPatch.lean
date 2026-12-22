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

/-! ## Section 3. Parallel-Tetrad Bianchi Hyperbolic Uniqueness for Synchronous Vacuum Metrics -/

private lemma sec3_mkSpacetimePt4_norm_le_add (u : ℝ) (x : Vec3) :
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

private lemma sec3_mkSpacetimePt4_sub_norm_le_add (t₁ t₂ : ℝ) (x₁ x₂ : Vec3) :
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

private lemma sec3_spatialPart4_sub_eq (p q : SpacetimePt4) :
    spatialPart4 (p - q) = spatialPart4 p - spatialPart4 q := by
  ext i; rfl

/-- One-dimensional iterated `intervalIntegral` Fubini swap for any jointly continuous integrand
`f : ℝ → ℝ → ℝ`, proved directly via parametric `HasDerivAt` and 1D FTC without product-measure
boilerplate. -/
private lemma intervalIntegral_swap_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (a₁ b₁ a₂ b₂ : ℝ) :
    (∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, f t₁ t₂) =
      ∫ t₂ in a₂..b₂, ∫ t₁ in a₁..b₁, f t₁ t₂ := by
  let L : ℝ → ℝ := fun y => ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..y, f t₁ t₂
  let g : ℝ → ℝ := fun t₂ => ∫ t₁ in a₁..b₁, f t₁ t₂
  let R : ℝ → ℝ := fun y => ∫ t₂ in a₂..y, g t₂
  have hg_cont : Continuous g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t₂ t₁ => f t₁ t₂) (hf.comp continuous_swap) a₁ b₁
  have hdR : ∀ y : ℝ, HasDerivAt R (g y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable (μ := volume) a₂ y)
      (hg_cont.stronglyMeasurableAtFilter volume (nhds y))
      hg_cont.continuousAt
  have hdL : ∀ y : ℝ, HasDerivAt L (g y) y := by
    intro y₀
    let s : Set ℝ := Metric.closedBall y₀ 1
    have hs_nhds : s ∈ nhds y₀ := Metric.closedBall_mem_nhds y₀ zero_lt_one
    have hK_rect : IsCompact (Set.uIcc a₁ b₁ ×ˢ s) :=
      isCompact_uIcc.prod (isCompact_closedBall y₀ 1)
    obtain ⟨B, hB⟩ := hK_rect.exists_bound_of_continuousOn hf.norm.continuousOn
    let M : ℝ := max B 0
    have hF_cont : ∀ y : ℝ, Continuous fun t₁ : ℝ => ∫ t₂ in a₂..y, f t₁ t₂ := fun y =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a₂ y
    have hF'_cont : ∀ y : ℝ, Continuous fun t₁ : ℝ => f t₁ y := fun y =>
      hf.comp (continuous_id.prodMk continuous_const)
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := a₁) (b := b₁)
      (F := fun y t₁ => ∫ t₂ in a₂..y, f t₁ t₂)
      (F' := fun y t₁ => f t₁ y)
      (bound := fun _ => M)
      hs_nhds
      (Eventually.of_forall fun y => (hF_cont y).aestronglyMeasurable)
      ((hF_cont y₀).intervalIntegrable (μ := volume) a₁ b₁)
      (hF'_cont y₀).aestronglyMeasurable
      (Eventually.of_forall fun t₁ ht₁ y hy => by
        have ht₁' : t₁ ∈ Set.uIcc a₁ b₁ := Set.uIoc_subset_uIcc ht₁
        exact le_trans (by simpa [norm_norm] using hB (t₁, y) ⟨ht₁', hy⟩) (le_max_left _ _))
      intervalIntegrable_const
      (Eventually.of_forall fun t₁ _ y _ => by
        have hft : Continuous fun t₂ : ℝ => f t₁ t₂ :=
          hf.comp (continuous_const.prodMk continuous_id)
        exact intervalIntegral.integral_hasDerivAt_right
          (hft.intervalIntegrable (μ := volume) a₂ y)
          (hft.stronglyMeasurableAtFilter volume (nhds y))
          hft.continuousAt)
    exact hmain.2
  have hsub_zero : ∀ y ∈ Set.uIcc a₂ b₂, HasDerivAt (fun r => L r - R r) 0 y := by
    intro y _
    have h := (hdL y).fun_sub (hdR y); rwa [sub_self] at h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsub_zero intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, L, R, intervalIntegral.integral_same, sub_self] at hftc
  linarith

/-- Nested open/compact product-box neighborhoods of `K₀ = S.truncSyncPast4 z_target` inside
`W_ext` that are vertically star-shaped around `u₀ = S.u_slice`. -/
private lemma exists_vert_star_box_nhd {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {z_target : SpacetimePt4} (hz_target : z_target ∈ S.P) (huz_ge : S.u_slice ≤ z_target 0)
    {W_ext : Set SpacetimePt4} (hW_open : IsOpen W_ext)
    (hK0_sub : S.truncSyncPast4 z_target ⊆ W_ext)
    {u_eq : ℝ} (hu_eq : S.u_slice < u_eq) :
    ∃ (δ_W : ℝ) (U_mid K_mid K_inner U_box K_box : Set SpacetimePt4),
      0 < δ_W ∧
      IsOpen U_mid ∧ IsCompact K_mid ∧ IsCompact K_inner ∧
      IsOpen U_box ∧ IsCompact K_box ∧
      z_target ∈ S.truncSyncPast4 z_target ∧
      S.truncSyncPast4 z_target ⊆ U_mid ∧
      U_mid ⊆ K_mid ∧ K_mid ⊆ K_inner ∧ K_inner ⊆ U_box ∧ U_box ⊆ K_box ∧ K_box ⊆ W_ext ∧
      (∀ z ∈ K_mid, ∀ w : SpacetimePt4,
        |w 0 - z 0| ≤ δ_W / 4 → ‖spatialPart4 w - spatialPart4 z‖ ≤ δ_W / 4 → w ∈ K_inner) ∧
      (∀ z ∈ U_box, z 0 < S.u_slice + 2 * δ_W → z 0 < u_eq) ∧
      (∀ z ∈ U_box, ∀ u' ∈ Set.uIcc S.u_slice (z 0),
        mkSpacetimePt4 u' (spatialPart4 z) ∈ U_box) := by
  let K₀ : Set SpacetimePt4 := S.truncSyncPast4 z_target
  have hK0_comp : IsCompact K₀ := S.htruncPast_compact z_target hz_target
  have hz_in_K0 : z_target ∈ K₀ := by
    dsimp only [K₀]; rw [S.htruncPast_def]
    refine ⟨hz_target, huz_ge, le_rfl, fun _ => spatialPart4 z_target, ?_, rfl, rfl⟩
    refine ⟨le_rfl, ?_, LipschitzWith.const' (spatialPart4 z_target) |>.lipschitzOnWith, ?_⟩
    · intro u hu
      have hu_eq' : u = z_target 0 := le_antisymm hu.2 hu.1
      rw [hu_eq', mkSpacetimePt4_eta]; exact hz_target
    · refine Eventually.of_forall fun u hu => ?_
      exfalso; exact lt_irrefl (z_target 0) (lt_trans hu.1 hu.2)
  have hrad : ∀ q : K₀, ∃ r > 0, Metric.ball (q : SpacetimePt4) r ⊆ W_ext := fun q =>
    Metric.isOpen_iff.mp hW_open q.1 (hK0_sub q.2)
  choose r_fn hr_pos hr_sub using hrad
  have hcov : K₀ ⊆ ⋃ q : K₀, Metric.ball (q : SpacetimePt4) (r_fn q / 2) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩
  obtain ⟨F_fin, hF_cov⟩ := hK0_comp.elim_finite_subcover
    (fun q : K₀ => Metric.ball (q : SpacetimePt4) (r_fn q / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hF_ne : F_fin.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hm := hF_cov hz_in_K0
    simp [h_empty] at hm
  let r_min : ℝ := F_fin.inf' hF_ne (fun q => r_fn q / 2)
  have hr_min_pos : 0 < r_min :=
    (Finset.lt_inf'_iff hF_ne).mpr fun q _ => half_pos (hr_pos q)
  have hball_W : ∀ q ∈ K₀, Metric.ball q r_min ⊆ W_ext := by
    intro q hq z hz
    have hq_cov := hF_cov hq
    simp only [Set.mem_iUnion] at hq_cov
    obtain ⟨q₀, hq₀_F, hqq₀⟩ := hq_cov
    apply hr_sub q₀
    rw [Metric.mem_ball] at hz hqq₀ ⊢
    have hle : r_min ≤ r_fn q₀ / 2 := Finset.inf'_le _ hq₀_F
    calc dist z (q₀ : SpacetimePt4)
        ≤ dist z q + dist q (q₀ : SpacetimePt4) := dist_triangle _ _ _
      _ < r_min + r_fn q₀ / 2 := add_lt_add hz hqq₀
      _ ≤ r_fn q₀ := by linarith
  let δ_W : ℝ := min (r_min / 4) ((u_eq - S.u_slice) / 4)
  have hδ_pos : 0 < δ_W := lt_min (by positivity) (by linarith)
  let boxOpen : ℝ → Set SpacetimePt4 := fun r =>
    {z : SpacetimePt4 | ∃ q ∈ K₀, |z 0 - q 0| < r ∧ ‖spatialPart4 z - spatialPart4 q‖ < r}
  let boxClosed : ℝ → Set SpacetimePt4 := fun r =>
    {z : SpacetimePt4 | ∃ q ∈ K₀, |z 0 - q 0| ≤ r ∧ ‖spatialPart4 z - spatialPart4 q‖ ≤ r}
  have hbox_open : ∀ r : ℝ, IsOpen (boxOpen r) := by
    intro r
    have heq : boxOpen r = ⋃ q ∈ K₀,
        {z : SpacetimePt4 | |z 0 - q 0| < r ∧ ‖spatialPart4 z - spatialPart4 q‖ < r} := by
      ext z; constructor
      · rintro ⟨q, hq, h1, h2⟩; exact Set.mem_iUnion₂.mpr ⟨q, hq, h1, h2⟩
      · intro hz; rcases Set.mem_iUnion₂.mp hz with ⟨q, hq, h1, h2⟩; exact ⟨q, hq, h1, h2⟩
    rw [heq]
    refine isOpen_biUnion fun q _ => ?_
    exact (isOpen_lt (((coordCLM4 0).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt ((continuous_spatialPart4.sub continuous_const).norm) continuous_const)
  have hbox_comp : ∀ r : ℝ, 0 ≤ r → IsCompact (boxClosed r) := by
    intro r hr
    let B_r : Set SpacetimePt4 := {w : SpacetimePt4 | |w 0| ≤ r ∧ ‖spatialPart4 w‖ ≤ r}
    have hBr_closed : IsClosed B_r :=
      (isClosed_le ((coordCLM4 0).continuous.abs) continuous_const).inter
        (isClosed_le (continuous_spatialPart4.norm) continuous_const)
    have hBr_bdd : Bornology.IsBounded B_r := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 * r, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← mkSpacetimePt4_eta w]
      calc ‖mkSpacetimePt4 (w 0) (spatialPart4 w)‖
          ≤ |w 0| + ‖spatialPart4 w‖ := sec3_mkSpacetimePt4_norm_le_add _ _
        _ ≤ 2 * r := by linarith [hw.1, hw.2]
    have hBr_comp : IsCompact B_r := Metric.isCompact_of_isClosed_isBounded hBr_closed hBr_bdd
    have himg : boxClosed r =
        (fun p : SpacetimePt4 × SpacetimePt4 => p.1 + p.2) '' (K₀ ×ˢ B_r) := by
      ext z
      constructor
      · rintro ⟨q, hq, h1, h2⟩
        refine ⟨(q, z - q), ⟨hq, ?_, ?_⟩, add_sub_cancel q z⟩
        · simpa using h1
        · simpa [sec3_spatialPart4_sub_eq] using h2
      · rintro ⟨⟨q, w⟩, ⟨hq, hw1, hw2⟩, rfl⟩
        refine ⟨q, hq, ?_, ?_⟩
        · simpa using hw1
        · have hsp : spatialPart4 (q + w) - spatialPart4 q = spatialPart4 w := by
            rw [← sec3_spatialPart4_sub_eq, add_sub_cancel_left]
          rwa [hsp]
    rw [himg]
    exact (hK0_comp.prod hBr_comp).image (continuous_fst.add continuous_snd)
  refine ⟨δ_W, boxOpen (δ_W / 4), boxClosed (δ_W / 4), boxClosed (δ_W / 2),
    boxOpen δ_W, boxClosed δ_W, hδ_pos,
    hbox_open _, hbox_comp _ (by positivity), hbox_comp _ (by positivity),
    hbox_open _, hbox_comp _ hδ_pos.le, hz_in_K0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; exact ⟨q, hq, by simp [hδ_pos], by simp [hδ_pos]⟩
  · rintro z ⟨q, hq, h1, h2⟩; exact ⟨q, hq, h1.le, h2.le⟩
  · rintro z ⟨q, hq, h1, h2⟩; exact ⟨q, hq, by linarith, by linarith⟩
  · rintro z ⟨q, hq, h1, h2⟩; exact ⟨q, hq, by linarith, by linarith⟩
  · rintro z ⟨q, hq, h1, h2⟩; exact ⟨q, hq, h1.le, h2.le⟩
  · rintro z ⟨q, hq, h1, h2⟩
    apply hball_W q hq
    rw [Metric.mem_ball, dist_eq_norm, ← mkSpacetimePt4_eta z, ← mkSpacetimePt4_eta q]
    have hle : δ_W ≤ r_min / 4 := min_le_left _ _
    calc ‖mkSpacetimePt4 (z 0) (spatialPart4 z) - mkSpacetimePt4 (q 0) (spatialPart4 q)‖
        ≤ |z 0 - q 0| + ‖spatialPart4 z - spatialPart4 q‖ := sec3_mkSpacetimePt4_sub_norm_le_add _ _ _ _
      _ ≤ 2 * δ_W := by linarith
      _ < r_min := by linarith
  · rintro z ⟨q, hq, h1, h2⟩ w hw1 hw2
    refine ⟨q, hq, ?_, ?_⟩
    · calc |w 0 - q 0| = |(w 0 - z 0) + (z 0 - q 0)| := by ring_nf
        _ ≤ |w 0 - z 0| + |z 0 - q 0| := abs_add_le _ _
        _ ≤ δ_W / 2 := by linarith
    · calc ‖spatialPart4 w - spatialPart4 q‖
          = ‖(spatialPart4 w - spatialPart4 z) + (spatialPart4 z - spatialPart4 q)‖ := by abel_nf
        _ ≤ ‖spatialPart4 w - spatialPart4 z‖ + ‖spatialPart4 z - spatialPart4 q‖ := norm_add_le _ _
        _ ≤ δ_W / 2 := by linarith
  · intro z _ hz0
    have hle : δ_W ≤ (u_eq - S.u_slice) / 4 := min_le_right _ _
    linarith
  · rintro z ⟨q, hq, h1, h2⟩ u' hu'
    have hq_ge : S.u_slice ≤ q 0 := by
      dsimp only [K₀] at hq; rw [S.htruncPast_def] at hq; exact hq.2.1
    let u_cl : ℝ := max S.u_slice (min (q 0) u')
    have hu_cl_mem : u_cl ∈ Icc S.u_slice (q 0) :=
      ⟨le_max_left _ _, max_le hq_ge (min_le_left _ _)⟩
    have hq'_mem : mkSpacetimePt4 u_cl (spatialPart4 q) ∈ K₀ :=
      S.htruncPast_vert z_target hz_target q hq u_cl hu_cl_mem
    refine ⟨mkSpacetimePt4 u_cl (spatialPart4 q), hq'_mem, ?_, ?_⟩
    · simp only [mkSpacetimePt4_zero]
      rw [Set.mem_uIcc] at hu'
      by_cases hlow : u' < S.u_slice
      · have hz_le : z 0 ≤ u' := by
          rcases hu' with ⟨ha, _⟩ | ⟨ha, _⟩
          · exfalso; linarith
          · exact ha
        have hmin_eq : min (q 0) u' = u' := min_eq_right (by linarith)
        have hcl_eq : u_cl = S.u_slice := by
          dsimp only [u_cl]; rw [hmin_eq]; exact max_eq_left hlow.le
        rw [hcl_eq, abs_of_neg (by linarith)]
        have h1' := (abs_lt.mp h1).1
        linarith
      · push Not at hlow
        by_cases hhigh : u' ≤ q 0
        · have hcl_eq : u_cl = u' := by
            dsimp only [u_cl]; rw [min_eq_right hhigh, max_eq_right hlow]
          rw [hcl_eq, sub_self, abs_zero]; exact hδ_pos
        · push Not at hhigh
          have hu'_le_z : u' ≤ z 0 := by
            rcases hu' with ⟨_, hb⟩ | ⟨_, hb⟩
            · exact hb
            · exfalso; linarith
          have hcl_eq : u_cl = q 0 := by
            dsimp only [u_cl]; rw [min_eq_left hhigh.le, max_eq_right hq_ge]
          rw [hcl_eq, abs_of_pos (by linarith)]
          have h1' := (abs_lt.mp h1).2
          linarith
    · simpa [spatialPart4_mkSpacetimePt4] using h2

/-- Any `C^∞` synchronous Lorentzian metric `g` on an open set `W_ext` has `PosDef` spatial block
`admSpatialBlock4 g z` and `christoffel4 g z μ 0 0 = 0` at every `z ∈ W_ext`. -/
private lemma sync_lorentzian_spatial_posDef_and_christoffel00
    {g : Sym2Field4} {W_ext : Set SpacetimePt4} (hW_open : IsOpen W_ext)
    (hg_lor : IsLorentzianMetric4 g W_ext)
    (hg_sync : ∀ z ∈ W_ext, g z 0 0 = -1 ∧
      ∀ i : Fin 3, g z 0 (spatialIdx4 i) = 0 ∧ g z (spatialIdx4 i) 0 = 0) :
    (∀ z ∈ W_ext, (admSpatialBlock4 g z).PosDef) ∧
    (∀ z ∈ W_ext, ∀ μ : Fin 4, christoffel4 g z μ 0 0 = 0) := by
  let e₀ : Fin 4 → ℝ := fun μ => if μ = 0 then 1 else 0
  refine ⟨?_, ?_⟩
  · intro z hz
    have hunit : dotProduct e₀ ((g z).mulVec e₀) = -1 := by
      simp [e₀, dotProduct, Matrix.mulVec, (hg_sync z hz).1]
    have hG_pos := (unitObserverMetric4_posDef hg_lor hz hunit).1
    have hsym_g := hg_lor.symm z hz
    have hH_herm : (admSpatialBlock4 g z).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      change g z (spatialIdx4 j) (spatialIdx4 i) = g z (spatialIdx4 i) (spatialIdx4 j)
      exact congrFun (congrFun hsym_g.eq (spatialIdx4 i)) (spatialIdx4 j)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH_herm, fun w hw => ?_⟩
    let v : Fin 4 → ℝ := spatialEmbed4 w
    have hv_ne : v ≠ 0 := by
      intro h0
      apply hw; ext i
      have := congrFun h0 (spatialIdx4 i)
      simpa [v] using this
    have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hG_pos).2 hv_ne
    have hcov0 : dotProduct v ((g z).mulVec e₀) = 0 := by
      have hge0 : ∀ μ : Fin 4, ((g z).mulVec e₀) μ = g z μ 0 := by
        intro μ; simp [e₀, Matrix.mulVec, dotProduct]
      simp_rw [dotProduct, hge0]
      rw [Fin.sum_univ_four]
      have hs := (hg_sync z hz).2
      have h1 : g z 1 0 = 0 := (hs 0).2
      have h2 : g z 2 0 = 0 := (hs 1).2
      have h3 : g z 3 0 = 0 := (hs 2).2
      simp [v, spatialEmbed4, h1, h2, h3]
    have heq_quad : dotProduct v ((unitObserverMetric4 g z e₀).mulVec v) =
        dotProduct w ((admSpatialBlock4 g z).mulVec w) := by
      have hu_cov : ∀ μ : Fin 4, unitObserverCovec4 g z e₀ μ = g z μ 0 := by
        intro μ; simp [unitObserverCovec4, e₀, Matrix.mulVec, dotProduct]
      have hsum_u : (∑ μ : Fin 4, v μ * unitObserverCovec4 g z e₀ μ) = 0 := by
        have hge0 : ∀ μ : Fin 4, ((g z).mulVec e₀) μ = g z μ 0 := by
          intro μ; simp [e₀, Matrix.mulVec, dotProduct]
        simp_rw [hu_cov, ← hge0]
        exact hcov0
      have hG_quad : dotProduct v ((unitObserverMetric4 g z e₀).mulVec v) =
          dotProduct v ((g z).mulVec v) + 2 * (∑ μ : Fin 4, v μ * unitObserverCovec4 g z e₀ μ) ^ 2 := by
        unfold unitObserverMetric4
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four]
        ring
      rw [hG_quad, hsum_u]
      have hH : ∀ i j : Fin 3, admSpatialBlock4 g z i j = g z (spatialIdx4 i) (spatialIdx4 j) :=
        fun _ _ => rfl
      have hv0 : v 0 = 0 := rfl
      have hv1 : v 1 = w 0 := rfl
      have hv2 : v 2 = w 1 := rfl
      have hv3 : v 3 = w 2 := rfl
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three,
        hv0, hv1, hv2, hv3, hH]
      change _ = w 0 * (g z 1 1 * w 0 + g z 1 2 * w 1 + g z 1 3 * w 2) +
        w 1 * (g z 2 1 * w 0 + g z 2 2 * w 1 + g z 2 3 * w 2) +
        w 2 * (g z 3 1 * w 0 + g z 3 2 * w 1 + g z 3 3 * w 2)
      ring
    simpa [← heq_quad] using hv_pos
  · intro z hz μ
    have hd0_σ : ∀ σ : Fin 4, pderivE4 0 (fun q => g q 0 σ) z = 0 := by
      intro σ
      by_cases hσ : σ = 0
      · subst hσ
        have hev : (fun q => g q 0 0) =ᶠ[nhds z] fun _ => (-1 : ℝ) := by
          filter_upwards [hW_open.mem_nhds hz] with q hq
          exact (hg_sync q hq).1
        unfold pderivE4; rw [hev.fderiv_eq]; simp [fderiv_const_apply]
      · have hpos : 0 < σ.val := Nat.pos_of_ne_zero fun h => hσ (Fin.ext h)
        let i : Fin 3 := ⟨σ.val - 1, by omega⟩
        have hσi : σ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
        rw [hσi]
        have hev : (fun q => g q 0 (spatialIdx4 i)) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
          filter_upwards [hW_open.mem_nhds hz] with q hq
          exact ((hg_sync q hq).2 i).1
        unfold pderivE4; rw [hev.fderiv_eq]; simp [fderiv_const_apply]
    have hdσ_00 : ∀ σ : Fin 4, pderivE4 σ (fun q => g q 0 0) z = 0 := by
      intro σ
      have hev : (fun q => g q 0 0) =ᶠ[nhds z] fun _ => (-1 : ℝ) := by
        filter_upwards [hW_open.mem_nhds hz] with q hq
        exact (hg_sync q hq).1
      unfold pderivE4; rw [hev.fderiv_eq]; simp [fderiv_const_apply]
    unfold christoffel4
    simp_rw [hd0_σ, hdσ_00]
    simp

/-- Vertical parallel transport along `e₀ = ∂_0` from `u = u₀` constructs `C^∞` Lorentzian
orthonormal frames `E₁, E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ` on `U_box` for two `C^∞`
synchronous Lorentzian metrics `g₁, g₂` agreeing on `{z ∈ W_ext | z 0 < u_eq}`, such that
`E₁ z = E₂ z` for all `z ∈ U_box` with `z 0 < u₀ + δ_W`. -/
private lemma exists_vertical_parallel_orthonormal_frames
    {W_ext U_box K_box : Set SpacetimePt4} {u₀ u_eq δ_W : ℝ}
    (hW_open : IsOpen W_ext) (hU_open : IsOpen U_box) (hK_comp : IsCompact K_box)
    (hK_nonempty : K_box.Nonempty)
    (hU_sub_K : U_box ⊆ K_box) (hK_sub_W : K_box ⊆ W_ext)
    (hδ_pos : 0 < δ_W)
    (hlow_lt : ∀ z ∈ U_box, z 0 < u₀ + 2 * δ_W → z 0 < u_eq)
    (hU_vert : ∀ z ∈ U_box, ∀ u' ∈ Set.uIcc u₀ (z 0),
      mkSpacetimePt4 u' (spatialPart4 z) ∈ U_box)
    {g₁ g₂ : Sym2Field4}
    (hg₁_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₁ z μ ν) W_ext)
    (hg₂_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₂ z μ ν) W_ext)
    (hg₁_lor : IsLorentzianMetric4 g₁ W_ext)
    (hg₂_lor : IsLorentzianMetric4 g₂ W_ext)
    (hg₁_sync : ∀ z ∈ W_ext, g₁ z 0 0 = -1 ∧
      ∀ i : Fin 3, g₁ z 0 (spatialIdx4 i) = 0 ∧ g₁ z (spatialIdx4 i) 0 = 0)
    (hg₂_sync : ∀ z ∈ W_ext, g₂ z 0 0 = -1 ∧
      ∀ i : Fin 3, g₂ z 0 (spatialIdx4 i) = 0 ∧ g₂ z (spatialIdx4 i) 0 = 0)
    (hg_eq_low : ∀ z ∈ W_ext, z 0 < u_eq → g₂ z = g₁ z) :
    ∃ (E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => E₁ z μ a) U_box) ∧
      (∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => E₂ z μ a) U_box) ∧
      (∀ z ∈ U_box, (E₁ z)ᵀ * g₁ z * E₁ z = etaMat4 ∧ (E₂ z)ᵀ * g₂ z * E₂ z = etaMat4) ∧
      (∀ z ∈ U_box, ∀ μ : Fin 4,
        E₁ z μ 0 = (if μ = 0 then 1 else 0) ∧ E₂ z μ 0 = (if μ = 0 then 1 else 0)) ∧
      (∀ z ∈ U_box, ∀ a : Fin 4,
        E₁ z 0 a = (if a = 0 then 1 else 0) ∧ E₂ z 0 a = (if a = 0 then 1 else 0)) ∧
      (∀ z ∈ U_box, ∀ α a : Fin 4,
        pderivE4 0 (fun q => E₁ q α a) z =
          - ∑ β : Fin 4, christoffel4 g₁ z α 0 β * E₁ z β a ∧
        pderivE4 0 (fun q => E₂ q α a) z =
          - ∑ β : Fin 4, christoffel4 g₂ z α 0 β * E₂ z β a) ∧
      (∀ z ∈ U_box, z 0 < u₀ + δ_W → E₁ z = E₂ z) := by
  let e₀ : Fin 4 → ℝ := fun μ => if μ = 0 then 1 else 0
  -- Single-metric vertical parallel frame builder with deterministic ODE data on `K_box`.
  have hbuild : ∀ (g : Sym2Field4),
      (∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) W_ext) →
      IsLorentzianMetric4 g W_ext →
      (∀ z ∈ W_ext, g z 0 0 = -1 ∧
        ∀ i : Fin 3, g z 0 (spatialIdx4 i) = 0 ∧ g z (spatialIdx4 i) 0 = 0) →
      ∃ (E : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ),
        (∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => E z μ a) U_box) ∧
        (∀ z ∈ U_box, (E z)ᵀ * g z * E z = etaMat4) ∧
        (∀ z ∈ U_box, ∀ μ : Fin 4, E z μ 0 = (if μ = 0 then 1 else 0)) ∧
        (∀ z ∈ U_box, ∀ a : Fin 4, E z 0 a = (if a = 0 then 1 else 0)) ∧
        (∀ z ∈ U_box, ∀ α a : Fin 4,
          pderivE4 0 (fun q => E q α a) z =
            - ∑ β : Fin 4, christoffel4 g z α 0 β * E z β a) ∧
        (∀ z ∈ U_box, ∀ a μ : Fin 4,
          E (mkSpacetimePt4 u₀ (spatialPart4 z)) μ a =
            if h0 : a = 0 then e₀ μ
            else spatialEmbed4
              (initSpatialTriad3 (admSpatialBlock4 g (mkSpacetimePt4 u₀ (spatialPart4 z)))
                ⟨a.val - 1, by
                  have : 0 < a.val := Nat.pos_of_ne_zero fun hv => h0 (Fin.ext hv)
                  omega⟩) μ) ∧
        (∀ z ∈ U_box, ∀ a μ : Fin 4, ∀ τ ∈ Set.uIcc (0 : ℝ) (z 0 - u₀),
          HasDerivAt (fun s => E (mkSpacetimePt4 (u₀ + s) (spatialPart4 z)) μ a)
            (- ∑ β : Fin 4,
                christoffel4 g (mkSpacetimePt4 (u₀ + τ) (spatialPart4 z)) μ 0 β *
                  E (mkSpacetimePt4 (u₀ + τ) (spatialPart4 z)) β a) τ) := by
    intro g hg_cd hg_lor hg_sync
    obtain ⟨hH_pos, hΓ00⟩ := sync_lorentzian_spatial_posDef_and_christoffel00 hW_open hg_lor hg_sync
    -- Uniform coercivity of `admSpatialBlock4 g` on compact `K_box`.
    let S2 : Set Vec3 := Metric.sphere (0 : Vec3) 1
    have hS2_comp : IsCompact S2 := isCompact_sphere (0 : Vec3) 1
    have hv0_S2 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3) ∈ S2 := by
      simp [S2]
    let Q_fn : SpacetimePt4 × Vec3 → ℝ := fun p =>
      dotProduct (fun i => p.2 i) ((admSpatialBlock4 g p.1).mulVec (fun i => p.2 i))
    have hQ_cont : ContinuousOn Q_fn (K_box ×ˢ S2) := by
      dsimp only [Q_fn, dotProduct, Matrix.mulVec, admSpatialBlock4, Matrix.of_apply]
      refine continuousOn_finsetSum _ fun i _ => ?_
      refine (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn).mul ?_
      refine continuousOn_finsetSum _ fun j _ => ?_
      have hg_ij : ContinuousOn (fun p : SpacetimePt4 × Vec3 =>
          g p.1 (spatialIdx4 i) (spatialIdx4 j)) (K_box ×ˢ S2) :=
        ((hg_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn.mono hK_sub_W).comp
          continuous_fst.continuousOn (fun p hp => hp.1)
      exact hg_ij.mul
        (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn)
    obtain ⟨p_min, hp_min_mem, hp_min_le⟩ :=
      (hK_comp.prod hS2_comp).exists_isMinOn (hK_nonempty.prod ⟨_, hv0_S2⟩) hQ_cont
    let c_min : ℝ := Q_fn p_min
    have hc_min_pos : 0 < c_min := by
      have hp2_ne : (fun i : Fin 3 => p_min.2 i) ≠ 0 := by
        intro h0
        have hnorm1 : ‖p_min.2‖ = 1 := by
          simpa [S2, Metric.mem_sphere, dist_zero_right] using hp_min_mem.2
        have hnorm0 : ‖p_min.2‖ = 0 := by
          rw [norm_eq_zero]; ext i; exact congrFun h0 i
        linarith
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp (hH_pos p_min.1 (hK_sub_W hp_min_mem.1))).2 hp2_ne
    have hcoercive : ∀ z ∈ K_box, ∀ w : Fin 3 → ℝ,
        c_min * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w ((admSpatialBlock4 g z).mulVec w) := by
      intro z hz w
      let v : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm w
      have hv_norm_sq : ‖v‖ ^ 2 = ∑ i : Fin 3, (w i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by simp [v]
      by_cases hv0 : ‖v‖ = 0
      · have hw0 : ∀ i : Fin 3, w i = 0 := by
          intro i
          have h0 : v = 0 := norm_eq_zero.mp hv0
          exact congrArg (fun u : Vec3 => u i) h0
        have hweq : w = 0 := funext hw0
        simp [hweq]
      · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
        let u_unit : Vec3 := ‖v‖⁻¹ • v
        have hu_S2 : u_unit ∈ S2 := by
          simp [S2, u_unit, norm_smul, inv_mul_cancel₀ hv0]
        have hmin_u : c_min ≤ Q_fn (z, u_unit) := hp_min_le ⟨hz, hu_S2⟩
        have hQ_scale : Q_fn (z, u_unit) = (‖v‖ ^ 2)⁻¹ * dotProduct w ((admSpatialBlock4 g z).mulVec w) := by
          dsimp only [Q_fn, u_unit, dotProduct, Matrix.mulVec]
          simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          change (‖v‖⁻¹ * w 0 * (admSpatialBlock4 g z 0 0 * (‖v‖⁻¹ * w 0) +
                admSpatialBlock4 g z 0 1 * (‖v‖⁻¹ * w 1) +
                admSpatialBlock4 g z 0 2 * (‖v‖⁻¹ * w 2)) +
              ‖v‖⁻¹ * w 1 * (admSpatialBlock4 g z 1 0 * (‖v‖⁻¹ * w 0) +
                admSpatialBlock4 g z 1 1 * (‖v‖⁻¹ * w 1) +
                admSpatialBlock4 g z 1 2 * (‖v‖⁻¹ * w 2)) +
              ‖v‖⁻¹ * w 2 * (admSpatialBlock4 g z 2 0 * (‖v‖⁻¹ * w 0) +
                admSpatialBlock4 g z 2 1 * (‖v‖⁻¹ * w 1) +
                admSpatialBlock4 g z 2 2 * (‖v‖⁻¹ * w 2))) = _
          have hinv_sq : ‖v‖⁻¹ * ‖v‖⁻¹ = (‖v‖ ^ 2)⁻¹ := by rw [sq, mul_inv]
          calc (‖v‖⁻¹ * w 0 * (admSpatialBlock4 g z 0 0 * (‖v‖⁻¹ * w 0) +
                  admSpatialBlock4 g z 0 1 * (‖v‖⁻¹ * w 1) +
                  admSpatialBlock4 g z 0 2 * (‖v‖⁻¹ * w 2)) +
                ‖v‖⁻¹ * w 1 * (admSpatialBlock4 g z 1 0 * (‖v‖⁻¹ * w 0) +
                  admSpatialBlock4 g z 1 1 * (‖v‖⁻¹ * w 1) +
                  admSpatialBlock4 g z 1 2 * (‖v‖⁻¹ * w 2)) +
                ‖v‖⁻¹ * w 2 * (admSpatialBlock4 g z 2 0 * (‖v‖⁻¹ * w 0) +
                  admSpatialBlock4 g z 2 1 * (‖v‖⁻¹ * w 1) +
                  admSpatialBlock4 g z 2 2 * (‖v‖⁻¹ * w 2)))
              = (‖v‖⁻¹ * ‖v‖⁻¹) * (w 0 * (admSpatialBlock4 g z 0 0 * w 0 + admSpatialBlock4 g z 0 1 * w 1 +
                  admSpatialBlock4 g z 0 2 * w 2) +
                w 1 * (admSpatialBlock4 g z 1 0 * w 0 + admSpatialBlock4 g z 1 1 * w 1 +
                  admSpatialBlock4 g z 1 2 * w 2) +
                w 2 * (admSpatialBlock4 g z 2 0 * w 0 + admSpatialBlock4 g z 2 1 * w 1 +
                  admSpatialBlock4 g z 2 2 * w 2)) := by ring
            _ = _ := by rw [hinv_sq]
        have hm := mul_le_mul_of_nonneg_left hmin_u (sq_nonneg ‖v‖)
        rw [hQ_scale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hv0), one_mul] at hm
        rwa [mul_comm, ← hv_norm_sq]
    let R_sq : ℝ := 2 + 3 / c_min
    have hR_sq_pos : 0 < R_sq := by positivity
    -- Any `g`-orthonormal frame at `z ∈ K_box` with `frame 0 = e₀` has `frame (A+1) 0 = 0` and
    -- total squared frame norm `≤ 1 + 3 / c_min < R_sq`.
    have hapriori : ∀ z ∈ K_box, ∀ frame : Fin 4 → Fin 4 → ℝ,
        frame 0 = e₀ →
        (∀ a b : Fin 4, dotProduct (frame a) ((g z).mulVec (frame b)) = minkowskiMetric4 z a b) →
        (∀ a : Fin 4, frame a 0 = if a = 0 then 1 else 0) ∧
        (∑ b : Fin 4, ∑ ν : Fin 4, (frame b ν) ^ 2 ≤ 1 + 3 / c_min) := by
      intro z hz frame hf0 horth
      have hz_W : z ∈ W_ext := hK_sub_W hz
      have h0_col : ∀ a : Fin 4, frame a 0 = if a = 0 then 1 else 0 := by
        intro a
        by_cases ha : a = 0
        · subst ha; rw [hf0]
        · simp only [ha, ↓reduceIte]
          have h0a := horth 0 a
          rw [hf0] at h0a
          have hmink : minkowskiMetric4 z 0 a = 0 := by
            simp [minkowskiMetric4, Ne.symm ha]
          have hlhs : dotProduct e₀ ((g z).mulVec (frame a)) = - frame a 0 := by
            have hs := hg_sync z hz_W
            have h01 : g z 0 1 = 0 := (hs.2 0).1
            have h02 : g z 0 2 = 0 := (hs.2 1).1
            have h03 : g z 0 3 = 0 := (hs.2 2).1
            simp only [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_four, hs.1, h01, h02, h03]
            norm_num
          linarith
      refine ⟨h0_col, ?_⟩
      have hA_bound : ∀ A : Fin 3,
          ∑ ν : Fin 4, (frame (spatialIdx4 A) ν) ^ 2 ≤ 1 / c_min := by
        intro A
        let w : Fin 3 → ℝ := fun i => frame (spatialIdx4 A) (spatialIdx4 i)
        have hAA := horth (spatialIdx4 A) (spatialIdx4 A)
        have hmink1 : minkowskiMetric4 z (spatialIdx4 A) (spatialIdx4 A) = 1 := by
          simp [minkowskiMetric4]
        have hfA0 : frame (spatialIdx4 A) 0 = 0 := by
          rw [h0_col (spatialIdx4 A)]; simp
        have hquad_eq : dotProduct (frame (spatialIdx4 A)) ((g z).mulVec (frame (spatialIdx4 A))) =
            dotProduct w ((admSpatialBlock4 g z).mulVec w) := by
          have hs := hg_sync z hz_W
          have h01 : g z 0 1 = 0 := (hs.2 0).1
          have h02 : g z 0 2 = 0 := (hs.2 1).1
          have h03 : g z 0 3 = 0 := (hs.2 2).1
          have h10 : g z 1 0 = 0 := (hs.2 0).2
          have h20 : g z 2 0 = 0 := (hs.2 1).2
          have h30 : g z 3 0 = 0 := (hs.2 2).2
          have hw0 : w 0 = frame (spatialIdx4 A) 1 := rfl
          have hw1 : w 1 = frame (spatialIdx4 A) 2 := rfl
          have hw2 : w 2 = frame (spatialIdx4 A) 3 := rfl
          have hH00 : admSpatialBlock4 g z 0 0 = g z 1 1 := rfl
          have hH01 : admSpatialBlock4 g z 0 1 = g z 1 2 := rfl
          have hH02 : admSpatialBlock4 g z 0 2 = g z 1 3 := rfl
          have hH10 : admSpatialBlock4 g z 1 0 = g z 2 1 := rfl
          have hH11 : admSpatialBlock4 g z 1 1 = g z 2 2 := rfl
          have hH12 : admSpatialBlock4 g z 1 2 = g z 2 3 := rfl
          have hH20 : admSpatialBlock4 g z 2 0 = g z 3 1 := rfl
          have hH21 : admSpatialBlock4 g z 2 1 = g z 3 2 := rfl
          have hH22 : admSpatialBlock4 g z 2 2 = g z 3 3 := rfl
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three,
            hfA0, h01, h02, h03, h10, h20, h30, hw0, hw1, hw2,
            hH00, hH01, hH02, hH10, hH11, hH12, hH20, hH21, hH22]
          ring
        have hc := hcoercive z hz w
        rw [← hquad_eq, hAA, hmink1] at hc
        have hsum4 : (∑ ν : Fin 4, (frame (spatialIdx4 A) ν) ^ 2) = ∑ i : Fin 3, (w i) ^ 2 := by
          rw [Fin.sum_univ_four, Fin.sum_univ_three, hfA0]
          dsimp [w, spatialIdx4]; norm_num
        rw [hsum4, le_div_iff₀ hc_min_pos, mul_comm]
        exact hc
      have h0_norm : ∑ ν : Fin 4, (frame 0 ν) ^ 2 = 1 := by
        rw [hf0, Fin.sum_univ_four]; simp [e₀]
      rw [Fin.sum_univ_four, h0_norm,
        show (1 : Fin 4) = spatialIdx4 0 from rfl,
        show (2 : Fin 4) = spatialIdx4 1 from rfl,
        show (3 : Fin 4) = spatialIdx4 2 from rfl]
      have h3div : 1 / c_min + 1 / c_min + 1 / c_min = 3 / c_min := by ring
      have hb0 := hA_bound 0
      have hb1 := hA_bound 1
      have hb2 := hA_bound 2
      linarith only [hb0, hb1, hb2, h3div]
    -- Build the smooth frame-transport correction field `V_frame` on `Ω_state = state20Pos ⁻¹' W_ext`.
    let Ω_state : Set State20 := state20Pos ⁻¹' W_ext
    have hΩ_open : IsOpen Ω_state := hW_open.preimage state20Pos.continuous
    let V_frame : State20 → State20 := fun Z =>
      mkState20 0 fun a μ =>
        if a = 0 then 0
        else - ∑ β : Fin 4, christoffel4 g (state20Pos Z) μ 0 β * state20Frame Z a β
    have hVf_cd : ContDiffOn ℝ (⊤ : ℕ∞) V_frame Ω_state := by
      have hinv : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g p)⁻¹ α β) W_ext :=
        contDiffOn_inv_matrix4 hg_cd fun p hp => ne_of_lt (hg_lor.det_neg p hp)
      have hdg : ∀ γ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 γ (fun q => g q α β)) W_ext :=
        fun γ α β => contDiffOn_infty.mpr fun m =>
          contDiffOn_pderivE4 hW_open (n := m) ((hg_cd α β).of_le (by simp)) γ
      have hΓ : ∀ ρ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => christoffel4 g p ρ α β) W_ext := by
        intro ρ α β
        unfold christoffel4
        refine (contDiffOn_const (c := (1 / 2 : ℝ))).mul (ContDiffOn.sum fun σ _ => ?_)
        exact (hinv ρ σ).mul (((hdg α β σ).add (hdg β α σ)).sub (hdg σ α β))
      have hrw : V_frame = fun Z : State20 =>
          ∑ a : Fin 4, ∑ μ : Fin 4,
            (if a = 0 then (0 : ℝ)
             else - ∑ β : Fin 4, christoffel4 g (state20Pos Z) μ 0 β * state20FrameComp a β Z) •
              basisState20 (frameIdx20 a μ) := by
        ext Z k
        dsimp [V_frame, mkState20, state20FrameComp, state20Frame]
        simp
      rw [hrw]
      refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun μ _ => ?_
      by_cases ha : a = 0
      · simp [ha, contDiffOn_const]
      · simp only [ha, ↓reduceIte]
        have hcoeff : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun Z : State20 => - ∑ β : Fin 4,
              christoffel4 g (state20Pos Z) μ 0 β * state20FrameComp a β Z) Ω_state := by
          refine ContDiffOn.neg (ContDiffOn.sum fun β _ => ?_)
          exact ((hΓ μ 0 β).comp state20Pos.contDiff.contDiffOn (fun _ hz => hz)).mul
            (state20FrameComp a β).contDiff.contDiffOn
        exact hcoeff.smul contDiffOn_const
    let K_state : Set State20 :=
      {Z : State20 | state20Pos Z ∈ K_box ∧
        ∑ b : Fin 4, ∑ ν : Fin 4, (state20Frame Z b ν) ^ 2 ≤ R_sq}
    have hK_state_comp : IsCompact K_state := by
      have hcl : IsClosed K_state :=
        (hK_comp.isClosed.preimage state20Pos.continuous).inter
          (isClosed_le (continuous_finsetSum _ fun b _ =>
            continuous_finsetSum _ fun ν _ => ((state20FrameComp b ν).continuous.pow 2))
            continuous_const)
      obtain ⟨B_pos, hB_pos⟩ := hK_comp.exists_bound_of_continuousOn continuous_norm.continuousOn
      have hbdd : Bornology.IsBounded K_state := by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨4 * max B_pos 0 + 16 * (R_sq + 1), fun Z hZ => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hZ_eq : Z = mkState20 (state20Pos Z) (state20Frame Z) := by
          ext k
          by_cases hk : k.val < 4
          · let μ : Fin 4 := ⟨k.val, hk⟩
            have hkμ : k = ⟨μ.val, by omega⟩ := rfl
            rw [hkμ]
            have h1 : (mkState20 (state20Pos Z) (state20Frame Z)) ⟨μ.val, by omega⟩ =
                state20Pos (mkState20 (state20Pos Z) (state20Frame Z)) μ := by
              rw [state20Pos_apply]
            rw [h1, state20Pos_mkState20, state20Pos_apply]
          · push Not at hk
            let a : Fin 4 := ⟨(k.val - 4) / 4, by omega⟩
            let ν : Fin 4 := ⟨(k.val - 4) % 4, by omega⟩
            have hk_fr : k = frameIdx20 a ν := by
              ext; dsimp [frameIdx20, a, ν]; omega
            rw [hk_fr]
            exact (state20Frame_mkState20 (state20Pos Z) (state20Frame Z) a ν).symm
        rw [hZ_eq]
        dsimp only [mkState20]
        have hp_le : ‖state20Pos Z‖ ≤ max B_pos 0 :=
          le_trans (by simpa [norm_norm] using hB_pos _ hZ.1) (le_max_left _ _)
        have h1 : ‖∑ ν : Fin 4, state20Pos Z ν • basisState20 ⟨ν.val, by omega⟩‖ ≤
            4 * max B_pos 0 := by
          calc ‖∑ ν : Fin 4, state20Pos Z ν • basisState20 ⟨ν.val, by omega⟩‖
              ≤ ∑ ν : Fin 4, ‖state20Pos Z ν • basisState20 ⟨ν.val, by omega⟩‖ := norm_sum_le _ _
            _ ≤ ∑ _ν : Fin 4, max B_pos 0 := by
                refine Finset.sum_le_sum fun ν _ => ?_
                rw [norm_smul]
                have hb1 : ‖basisState20 ⟨ν.val, by omega⟩‖ = 1 := by
                  simp [basisState20]
                rw [hb1, mul_one]
                have hc_le : ‖state20Pos Z ν‖ ≤ ‖state20Pos Z‖ :=
                  PiLp.norm_apply_le (state20Pos Z) ν
                exact le_trans hc_le hp_le
            _ = 4 * max B_pos 0 := by simp
        have h2 : ‖∑ b : Fin 4, ∑ ν : Fin 4, state20Frame Z b ν • basisState20 (frameIdx20 b ν)‖ ≤
            16 * (R_sq + 1) := by
          calc ‖∑ b : Fin 4, ∑ ν : Fin 4, state20Frame Z b ν • basisState20 (frameIdx20 b ν)‖
              ≤ ∑ b : Fin 4, ‖∑ ν : Fin 4, state20Frame Z b ν • basisState20 (frameIdx20 b ν)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ b : Fin 4, ∑ ν : Fin 4, ‖state20Frame Z b ν • basisState20 (frameIdx20 b ν)‖ :=
                Finset.sum_le_sum fun b _ => norm_sum_le _ _
            _ ≤ ∑ _b : Fin 4, ∑ _ν : Fin 4, (R_sq + 1) := by
                refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun ν _ => ?_
                rw [norm_smul]
                have hb1 : ‖basisState20 (frameIdx20 b ν)‖ = 1 := by
                  simp [basisState20]
                rw [hb1, mul_one, Real.norm_eq_abs]
                have hsq_le : (state20Frame Z b ν) ^ 2 ≤ R_sq := by
                  have ha : (state20Frame Z b ν) ^ 2 ≤ ∑ ν' : Fin 4, (state20Frame Z b ν') ^ 2 :=
                    Finset.single_le_sum (f := fun ν' => (state20Frame Z b ν') ^ 2)
                      (fun _ _ => sq_nonneg _) (Finset.mem_univ ν)
                  have hb : (∑ ν' : Fin 4, (state20Frame Z b ν') ^ 2) ≤
                      ∑ b' : Fin 4, ∑ ν' : Fin 4, (state20Frame Z b' ν') ^ 2 :=
                    Finset.single_le_sum (f := fun b' => ∑ ν' : Fin 4, (state20Frame Z b' ν') ^ 2)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
                  exact le_trans ha (le_trans hb hZ.2)
                nlinarith [sq_nonneg (|state20Frame Z b ν| - 1), sq_abs (state20Frame Z b ν)]
            _ = 16 * (R_sq + 1) := by simp; ring
        exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
      exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
    have hK_state_sub : K_state ⊆ Ω_state := fun Z hZ => hK_sub_W hZ.1
    obtain ⟨U_eq_raw, K_supp, χ_cut, hUeq_open, hK_Ueq, hUeq_Ω, hKsupp_comp, hKsupp_Ω,
      hχ_cd, _, hχ_one, hχ_zero⟩ :=
      exists_smooth_compact_cutoff_euclidean hK_state_comp hΩ_open hK_state_sub
    classical
    let V_f_ext : State20 → State20 := fun Z =>
      if Z ∈ Ω_state then χ_cut Z • V_frame Z else 0
    have hVf_ext_cd : ContDiff ℝ (⊤ : ℕ∞) V_f_ext := by
      rw [contDiff_iff_contDiffAt]
      intro Z
      by_cases hZ : Z ∈ Ω_state
      · have hev : V_f_ext =ᶠ[nhds Z] fun Y => χ_cut Y • V_frame Y := by
          filter_upwards [hΩ_open.mem_nhds hZ] with Y hY; simp [V_f_ext, hY]
        exact (hχ_cd.contDiffAt.smul (hVf_cd.contDiffAt (hΩ_open.mem_nhds hZ))).congr_of_eventuallyEq hev
      · have hZ_not : Z ∈ K_suppᶜ := fun hm => hZ (hKsupp_Ω hm)
        have hev : V_f_ext =ᶠ[nhds Z] fun _ => (0 : State20) := by
          filter_upwards [hKsupp_comp.isClosed.isOpen_compl.mem_nhds hZ_not] with Y hY
          have h0 : χ_cut Y = 0 := hχ_zero Y hY
          by_cases hYΩ : Y ∈ Ω_state <;> simp [V_f_ext, hYΩ, h0]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hVf_pos_zero : ∀ Z : State20, state20Pos (V_f_ext Z) = 0 := by
      intro Z
      dsimp only [V_f_ext]
      split_ifs
      · rw [map_smul, show state20Pos (V_frame Z) = 0 from state20Pos_mkState20 _ _, smul_zero]
      · exact map_zero state20Pos
    have hVf_0_zero : ∀ Z : State20, ∀ μ : Fin 4, state20Frame (V_f_ext Z) 0 μ = 0 := by
      intro Z μ
      change state20FrameComp 0 μ (V_f_ext Z) = 0
      dsimp only [V_f_ext]
      split_ifs
      · rw [map_smul]
        have h0 : state20FrameComp 0 μ (V_frame Z) = 0 := by
          change state20Frame (V_frame Z) 0 μ = 0
          simp [V_frame]
        rw [h0, smul_zero]
      · exact map_zero _
    let V_ext : State20 → State20 := fun Z => mkState20 (basisE4 0) 0 + V_f_ext Z
    have hVext_cd : ContDiff ℝ (⊤ : ℕ∞) V_ext := contDiff_const.add hVf_ext_cd
    obtain ⟨B_fd, hB_fd⟩ := hKsupp_comp.exists_bound_of_continuousOn
      ((hVext_cd.continuous_fderiv (by simp)).norm.continuousOn)
    let K_lip : ℝ := max B_fd 0
    have hKlip_nn : 0 ≤ K_lip := le_max_right _ _
    have hVext_lip : ∀ Z : State20, ‖fderiv ℝ V_ext Z‖ ≤ K_lip := by
      intro Z
      by_cases hZ : Z ∈ K_supp
      · exact le_trans (by simpa [norm_norm] using hB_fd Z hZ) (le_max_left _ _)
      · have hev : V_ext =ᶠ[nhds Z] fun _ => mkState20 (basisE4 0) 0 := by
          filter_upwards [hKsupp_comp.isClosed.isOpen_compl.mem_nhds hZ] with Y hY
          have h0 : χ_cut Y = 0 := hχ_zero Y hY
          dsimp only [V_ext, V_f_ext]
          by_cases hYΩ : Y ∈ Ω_state <;> simp [hYΩ, h0]
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
        exact hKlip_nn
    obtain ⟨flow, hflow_cd, hflow_zero, hflow_ode, _⟩ :=
      exists_global_smooth_ode_flow hVext_cd hKlip_nn hVext_lip
    -- Exact position and `a = 0` column formulas along `flow` for ALL `τ ∈ ℝ`.
    have hflow_pos : ∀ (τ : ℝ) (Z₀ : State20),
        state20Pos (flow τ Z₀) = state20Pos Z₀ + τ • basisE4 0 := by
      intro τ Z₀
      let F : ℝ → SpacetimePt4 := fun s => state20Pos (flow s Z₀) - (state20Pos Z₀ + s • basisE4 0)
      have hdF : ∀ s : ℝ, HasDerivAt F 0 s := by
        intro s
        have h1 : HasDerivAt (fun r => state20Pos (flow r Z₀)) (state20Pos (V_ext (flow s Z₀))) s :=
          state20Pos.hasFDerivAt.comp_hasDerivAt s (hflow_ode s Z₀)
        have hpos_V : state20Pos (V_ext (flow s Z₀)) = basisE4 0 := by
          dsimp only [V_ext]
          rw [map_add, state20Pos_mkState20, hVf_pos_zero, add_zero]
        rw [hpos_V] at h1
        have h2 : HasDerivAt (fun r : ℝ => state20Pos Z₀ + r • basisE4 0) (basisE4 0) s := by
          simpa using ((hasDerivAt_id s).smul_const (basisE4 0)).const_add (state20Pos Z₀)
        have hsub := h1.fun_sub h2
        rwa [sub_self] at hsub
      have hcoord : ∀ μ : Fin 4, F τ μ = F 0 μ := by
        intro μ
        have hdc : ∀ s ∈ Set.uIcc 0 τ, HasDerivAt ((coordCLM4 μ) ∘ F) 0 s := by
          intro s _
          have hc := (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt s (hdF s)
          rwa [map_zero] at hc
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdc intervalIntegrable_const
        rw [intervalIntegral.integral_zero] at hftc
        have hftc' : 0 = F τ μ - F 0 μ := hftc
        linarith
      have hF0 : F 0 = 0 := by simp [F, hflow_zero]
      have hFτ : F τ = 0 := by ext μ; rw [hcoord μ, hF0]
      exact sub_eq_zero.mp hFτ
    have hflow_col0 : ∀ (τ : ℝ) (Z₀ : State20) (μ : Fin 4),
        state20Frame (flow τ Z₀) 0 μ = state20Frame Z₀ 0 μ := by
      intro τ Z₀ μ
      have hdc : ∀ s ∈ Set.uIcc 0 τ,
          HasDerivAt (fun r => state20Frame (flow r Z₀) 0 μ) 0 s := by
        intro s _
        have h1 : HasDerivAt (fun r => state20FrameComp 0 μ (flow r Z₀))
            (state20FrameComp 0 μ (V_ext (flow s Z₀))) s :=
          (state20FrameComp 0 μ).hasFDerivAt.comp_hasDerivAt s (hflow_ode s Z₀)
        have hval : state20FrameComp 0 μ (V_ext (flow s Z₀)) = 0 := by
          change state20Frame (V_ext (flow s Z₀)) 0 μ = 0
          dsimp only [V_ext]
          change state20FrameComp 0 μ (mkState20 (basisE4 0) 0 + V_f_ext (flow s Z₀)) = 0
          rw [map_add]
          change state20Frame (mkState20 (basisE4 0) 0) 0 μ +
            state20Frame (V_f_ext (flow s Z₀)) 0 μ = 0
          rw [state20Frame_mkState20, hVf_0_zero]; simp
        rwa [hval] at h1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdc intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, hflow_zero] at hftc
      linarith
    -- Initial state `Z_init x` on `u = u₀`.
    let initFrame : Vec3 → Fin 4 → Fin 4 → ℝ := fun x a μ =>
      if h0 : a = 0 then e₀ μ
      else spatialEmbed4
        (initSpatialTriad3 (admSpatialBlock4 g (mkSpacetimePt4 u₀ x))
          ⟨a.val - 1, by
            have : 0 < a.val := Nat.pos_of_ne_zero fun hv => h0 (Fin.ext hv)
            omega⟩) μ
    let Z_init : Vec3 → State20 := fun x => mkState20 (mkSpacetimePt4 u₀ x) (initFrame x)
    let E : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ := fun z μ a =>
      state20Frame (flow (z 0 - u₀) (Z_init (spatialPart4 z))) a μ
    -- Smoothness of `E` on `U_box`.
    have hmk_u0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => mkSpacetimePt4 u₀ (spatialPart4 z)) := by
      have hrw : (fun z : SpacetimePt4 => mkSpacetimePt4 u₀ (spatialPart4 z)) =
          fun z => u₀ • basisE4 0 + ∑ i : Fin 3, ((coordCLM4 (spatialIdx4 i)) z) • basisE4 (spatialIdx4 i) := by
        funext z; ext ν; rw [mkSpacetimePt4_eq_basis_sum]; rfl
      rw [hrw]
      exact contDiff_const.add (ContDiff.sum fun i _ => (coordCLM4 (spatialIdx4 i)).contDiff.smul contDiff_const)
    have hu0_maps_W : Set.MapsTo (fun z : SpacetimePt4 => mkSpacetimePt4 u₀ (spatialPart4 z)) U_box W_ext :=
      fun z hz => hK_sub_W (hU_sub_K (hU_vert z hz u₀ Set.left_mem_uIcc))
    have hZ_init_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => Z_init (spatialPart4 z)) U_box := by
      have htriad_cd := contDiffOn_initSpatialTriad3
        (U := W_ext) (h := admSpatialBlock4 g)
        (fun i j => hg_cd (spatialIdx4 i) (spatialIdx4 j)) hH_pos
      have hrw : (fun z : SpacetimePt4 => Z_init (spatialPart4 z)) = fun z =>
          (∑ ν : Fin 4, ((coordCLM4 ν) (mkSpacetimePt4 u₀ (spatialPart4 z))) •
            basisState20 ⟨ν.val, by omega⟩) +
          ∑ a : Fin 4, ∑ ν : Fin 4,
            (initFrame (spatialPart4 z) a ν) • basisState20 (frameIdx20 a ν) := by
        funext z; rfl
      rw [hrw]
      refine (ContDiffOn.sum fun ν _ =>
        ((coordCLM4 ν).contDiff.comp hmk_u0_cd).contDiffOn.smul contDiffOn_const).add
        (ContDiffOn.sum fun a _ => ContDiffOn.sum fun ν _ => ?_)
      by_cases ha : a = 0
      · subst ha; simp [initFrame, contDiffOn_const]
      · by_cases hν : ν = 0
        · subst hν; simp [initFrame, ha, spatialEmbed4, contDiffOn_const]
        · have hpos_a : 0 < a.val := Nat.pos_of_ne_zero fun hv => ha (Fin.ext hv)
          have hpos_ν : 0 < ν.val := Nat.pos_of_ne_zero fun hv => hν (Fin.ext hv)
          let A : Fin 3 := ⟨a.val - 1, by omega⟩
          let i : Fin 3 := ⟨ν.val - 1, by omega⟩
          have hfn : ∀ x : SpacetimePt4, initFrame (spatialPart4 x) a ν =
              initSpatialTriad3 (admSpatialBlock4 g (mkSpacetimePt4 u₀ (spatialPart4 x))) A i := by
            intro x; simp [initFrame, ha, spatialEmbed4, hν, A, i]
          simp_rw [hfn]
          exact ((htriad_cd A i).comp hmk_u0_cd.contDiffOn hu0_maps_W).smul contDiffOn_const
    have hE_cd : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => E z μ a) U_box := by
      intro μ a
      have hpair : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z : SpacetimePt4 => (z 0 - u₀, Z_init (spatialPart4 z))) U_box :=
        ((coordCLM4 0).contDiff.sub contDiff_const).contDiffOn.prodMk hZ_init_cd
      exact (state20FrameComp a μ).contDiff.comp_contDiffOn
        (hflow_cd.comp_contDiffOn hpair)
    -- Orthonormality of `initFrame (spatialPart4 z)` at `(u₀, spatialPart4 z)` for `z ∈ U_box`.
    have hinit_orth : ∀ z ∈ U_box, ∀ a b : Fin 4,
        let q₀ := mkSpacetimePt4 u₀ (spatialPart4 z)
        dotProduct (initFrame (spatialPart4 z) a) ((g q₀).mulVec (initFrame (spatialPart4 z) b)) =
          minkowskiMetric4 q₀ a b := by
      intro z hz a b q₀
      have hq₀_W : q₀ ∈ W_ext := hu0_maps_W hz
      have hs := hg_sync q₀ hq₀_W
      have htr := initSpatialTriad3_orthonormal (hH_pos q₀ hq₀_W)
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb
          simp [initFrame, e₀, minkowskiMetric4, dotProduct, Matrix.mulVec, hs.1]
        · have h01 : g q₀ 0 1 = 0 := (hs.2 0).1
          have h02 : g q₀ 0 2 = 0 := (hs.2 1).1
          have h03 : g q₀ 0 3 = 0 := (hs.2 2).1
          simp [initFrame, hb, e₀, spatialEmbed4, minkowskiMetric4,
            Ne.symm hb, dotProduct, Matrix.mulVec, Fin.sum_univ_four, h01, h02, h03]
      · by_cases hb : b = 0
        · subst hb
          have h10 : g q₀ 1 0 = 0 := (hs.2 0).2
          have h20 : g q₀ 2 0 = 0 := (hs.2 1).2
          have h30 : g q₀ 3 0 = 0 := (hs.2 2).2
          simp [initFrame, ha, e₀, spatialEmbed4, minkowskiMetric4,
            dotProduct, Matrix.mulVec, Fin.sum_univ_four, h10, h20, h30]
        · have hpos_a : 0 < a.val := Nat.pos_of_ne_zero fun hv => ha (Fin.ext hv)
          have hpos_b : 0 < b.val := Nat.pos_of_ne_zero fun hv => hb (Fin.ext hv)
          let A : Fin 3 := ⟨a.val - 1, by omega⟩
          let B : Fin 3 := ⟨b.val - 1, by omega⟩
          have hab_eq : (a = b) ↔ (A = B) := by
            constructor
            · intro h; subst h; rfl
            · intro h; ext; have hv := congrArg Fin.val h; dsimp [A, B] at hv; omega
          have hquad : dotProduct (initFrame (spatialPart4 z) a)
              ((g q₀).mulVec (initFrame (spatialPart4 z) b)) =
              dotProduct (initSpatialTriad3 (admSpatialBlock4 g q₀) A)
                ((admSpatialBlock4 g q₀).mulVec (initSpatialTriad3 (admSpatialBlock4 g q₀) B)) := by
            have h01 : g q₀ 0 1 = 0 := (hs.2 0).1
            have h02 : g q₀ 0 2 = 0 := (hs.2 1).1
            have h03 : g q₀ 0 3 = 0 := (hs.2 2).1
            have h10 : g q₀ 1 0 = 0 := (hs.2 0).2
            have h20 : g q₀ 2 0 = 0 := (hs.2 1).2
            have h30 : g q₀ 3 0 = 0 := (hs.2 2).2
            have hH : ∀ i j : Fin 3, admSpatialBlock4 g q₀ i j = g q₀ (spatialIdx4 i) (spatialIdx4 j) :=
              fun _ _ => rfl
            simp only [initFrame, ha, hb, ↓reduceDIte, spatialEmbed4, dotProduct, Matrix.mulVec,
              Fin.sum_univ_four, Fin.sum_univ_three, h01, h02, h03, h10, h20, h30, hH]
            change _ = (initSpatialTriad3 (admSpatialBlock4 g q₀) A 0 *
                (g q₀ 1 1 * initSpatialTriad3 (admSpatialBlock4 g q₀) B 0 +
                 g q₀ 1 2 * initSpatialTriad3 (admSpatialBlock4 g q₀) B 1 +
                 g q₀ 1 3 * initSpatialTriad3 (admSpatialBlock4 g q₀) B 2) +
              initSpatialTriad3 (admSpatialBlock4 g q₀) A 1 *
                (g q₀ 2 1 * initSpatialTriad3 (admSpatialBlock4 g q₀) B 0 +
                 g q₀ 2 2 * initSpatialTriad3 (admSpatialBlock4 g q₀) B 1 +
                 g q₀ 2 3 * initSpatialTriad3 (admSpatialBlock4 g q₀) B 2) +
              initSpatialTriad3 (admSpatialBlock4 g q₀) A 2 *
                (g q₀ 3 1 * initSpatialTriad3 (admSpatialBlock4 g q₀) B 0 +
                 g q₀ 3 2 * initSpatialTriad3 (admSpatialBlock4 g q₀) B 1 +
                 g q₀ 3 3 * initSpatialTriad3 (admSpatialBlock4 g q₀) B 2))
            dsimp [q₀, A, B]; ring
          rw [hquad, htr A B]
          simp [minkowskiMetric4, Matrix.diagonal_apply, ha, hab_eq]
    -- When `Z ∈ U_eq_raw` and `state20Frame Z 0 = e₀`, `V_ext Z = geodesicFrameSpray20 g Z`.
    have hVext_eq_spray : ∀ Z ∈ U_eq_raw, state20Frame Z 0 = e₀ →
        V_ext Z = geodesicFrameSpray20 g Z := by
      intro Z hZ_U hf0
      have hZ_Ω : Z ∈ Ω_state := hUeq_Ω hZ_U
      have hχ1 : χ_cut Z = 1 := hχ_one Z hZ_U
      have hpos_eq : (∑ μ : Fin 4, state20Frame Z 0 μ • basisE4 μ) = basisE4 0 := by
        rw [hf0, Fin.sum_univ_four]; simp [e₀]
      have hΓ_z := hΓ00 (state20Pos Z) hZ_Ω
      have hmk_add : ∀ (p : SpacetimePt4) (F : Fin 4 → Fin 4 → ℝ),
          mkState20 p 0 + mkState20 0 F = mkState20 p F := by
        intro p F; ext k; dsimp [mkState20]; simp
      dsimp only [V_ext, V_f_ext, V_frame, geodesicFrameSpray20]
      rw [ite_eq_left_iff.mpr fun h => (h hZ_Ω).elim, hχ1, one_smul, hmk_add, hpos_eq]
      refine congrArg (mkState20 (basisE4 0)) ?_
      funext a μ
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte, hf0, e₀, Fin.sum_univ_four, hΓ_z μ]
        norm_num
      · simp only [ha, ↓reduceIte, hf0, e₀, Fin.sum_univ_four]
        norm_num
    -- Bootstrap along vertical segments `τ ∈ uIcc 0 (z 0 - u₀)` for `z ∈ U_box`:
    -- every `flow τ (Z_init (spatialPart4 z))` stays in `K_state ⊆ U_eq_raw` and remains `g`-orthonormal!
    have hseg_props : ∀ z ∈ U_box, ∀ τ ∈ Set.uIcc (0 : ℝ) (z 0 - u₀),
        let Zτ := flow τ (Z_init (spatialPart4 z))
        Zτ ∈ K_state ∧
        (∀ a b : Fin 4,
          dotProduct (state20Frame Zτ a) ((g (state20Pos Zτ)).mulVec (state20Frame Zτ b)) =
            minkowskiMetric4 (state20Pos Zτ) a b) := by
      intro z hz
      let Z₀ := Z_init (spatialPart4 z)
      let τ_end := z 0 - u₀
      have hpos_τ : ∀ s : ℝ, state20Pos (flow s Z₀) = mkSpacetimePt4 (u₀ + s) (spatialPart4 z) := by
        intro s
        rw [hflow_pos s Z₀]
        dsimp only [Z₀, Z_init]
        rw [state20Pos_mkState20]
        ext ν; fin_cases ν <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      have hcol0_τ : ∀ s : ℝ, state20Frame (flow s Z₀) 0 = e₀ := by
        intro s; ext μ
        rw [hflow_col0 s Z₀ μ]
        dsimp only [Z₀, Z_init]
        rw [state20Frame_mkState20]; simp [initFrame]
      have hpos_in_K : ∀ s ∈ Set.uIcc (0 : ℝ) τ_end, state20Pos (flow s Z₀) ∈ K_box := by
        intro s hs
        rw [hpos_τ s]
        apply hU_sub_K
        apply hU_vert z hz (u₀ + s)
        rw [Set.mem_uIcc] at hs ⊢
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by linarith, by linarith⟩
        · right; exact ⟨by linarith, by linarith⟩
      -- Prove conservation whenever `flow r Z₀ ∈ U_eq_raw` for all `r ∈ uIcc 0 s`.
      have horth_of_in_Ueq : ∀ s ∈ Set.uIcc (0 : ℝ) τ_end,
          (∀ r ∈ Set.uIcc (0 : ℝ) s, flow r Z₀ ∈ U_eq_raw) →
          (∀ a b : Fin 4,
            dotProduct (state20Frame (flow s Z₀) a)
              ((g (state20Pos (flow s Z₀))).mulVec (state20Frame (flow s Z₀) b)) =
              minkowskiMetric4 (state20Pos (flow s Z₀)) a b) ∧
          flow s Z₀ ∈ K_state := by
        intro s hs h_all
        have hg_c1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun p => g p α β) W_ext :=
          fun α β => (hg_cd α β).of_le (by simp)
        have horth_s : ∀ a b : Fin 4,
            dotProduct (state20Frame (flow s Z₀) a)
              ((g (state20Pos (flow s Z₀))).mulVec (state20Frame (flow s Z₀) b)) =
              minkowskiMetric4 (state20Pos (flow s Z₀)) a b := by
          intro a b
          by_cases hs0 : 0 ≤ s
          · have h_icc : Set.uIcc 0 s = Icc 0 s := Set.uIcc_of_le hs0
            have hconst := geodesicFrameSpray20_inner_const hW_open hg_c1 hg_lor hs0
              (z := fun r => flow r Z₀)
              (fun r hr => hUeq_Ω (h_all r (by rwa [h_icc])))
              (fun r hr => by
                have hd := (hflow_ode r Z₀).hasDerivWithinAt (s := Icc 0 s)
                rwa [hVext_eq_spray _ (h_all r (by rwa [h_icc])) (hcol0_τ r)] at hd)
              a b ⟨hs0, le_rfl⟩
            rw [hconst, hflow_zero]
            dsimp only [Z₀, Z_init]
            have hfr : ∀ c : Fin 4, state20Frame (mkState20 (mkSpacetimePt4 u₀ (spatialPart4 z))
                (initFrame (spatialPart4 z))) c = initFrame (spatialPart4 z) c := by
              intro c; ext ν; exact state20Frame_mkState20 _ _ c ν
            rw [hfr a, hfr b, state20Pos_mkState20, hinit_orth z hz a b]
            rfl
          · push Not at hs0
            have h_icc : Set.uIcc 0 s = Icc s 0 := Set.uIcc_of_ge hs0.le
            have hconst := geodesicFrameSpray20_inner_const hW_open hg_c1 hg_lor hs0.le
              (z := fun r => flow r Z₀)
              (fun r hr => hUeq_Ω (h_all r (by rwa [h_icc])))
              (fun r hr => by
                have hd := (hflow_ode r Z₀).hasDerivWithinAt (s := Icc s 0)
                rwa [hVext_eq_spray _ (h_all r (by rwa [h_icc])) (hcol0_τ r)] at hd)
              a b ⟨hs0.le, le_rfl⟩
            rw [← hconst, hflow_zero]
            dsimp only [Z₀, Z_init]
            have hfr : ∀ c : Fin 4, state20Frame (mkState20 (mkSpacetimePt4 u₀ (spatialPart4 z))
                (initFrame (spatialPart4 z))) c = initFrame (spatialPart4 z) c := by
              intro c; ext ν; exact state20Frame_mkState20 _ _ c ν
            rw [hfr a, hfr b, state20Pos_mkState20, hinit_orth z hz a b]
            rfl
        refine ⟨horth_s, hpos_in_K s hs, ?_⟩
        have hap := (hapriori (state20Pos (flow s Z₀)) (hpos_in_K s hs)
          (state20Frame (flow s Z₀)) (hcol0_τ s) horth_s).2
        dsimp only [R_sq]; linarith
      -- Connectedness / infimum-supremum exit argument on `uIcc 0 τ_end`.
      have hflow_cont : Continuous (fun r : ℝ => flow r Z₀) :=
        hflow_cd.continuous.comp (continuous_id.prodMk continuous_const)
      have hZ0_K : flow 0 Z₀ ∈ K_state := by
        refine (horth_of_in_Ueq 0 Set.left_mem_uIcc ?_).2
        intro r hr
        rw [Set.uIcc_self, Set.mem_singleton_iff] at hr
        subst hr
        rw [hflow_zero]
        apply hK_Ueq
        refine ⟨by simpa [hflow_zero] using hpos_in_K 0 Set.left_mem_uIcc, ?_⟩
        have hpos0 : state20Pos Z₀ = mkSpacetimePt4 u₀ (spatialPart4 z) := state20Pos_mkState20 _ _
        have hfr0 : state20Frame Z₀ = initFrame (spatialPart4 z) := by
          ext c ν; exact state20Frame_mkState20 _ _ c ν
        have hap0 := (hapriori (mkSpacetimePt4 u₀ (spatialPart4 z))
          (by simpa [hpos0, hflow_zero] using hpos_in_K 0 Set.left_mem_uIcc)
          (initFrame (spatialPart4 z))
          (by ext ν; simp [initFrame])
          (hinit_orth z hz)).2
        rw [hfr0]; dsimp only [R_sq]; linarith
      have hall_in_Ueq : ∀ r ∈ Set.uIcc (0 : ℝ) τ_end, flow r Z₀ ∈ U_eq_raw := by
        by_contra hnot
        push Not at hnot
        obtain ⟨r_bad, hr_bad_mem, hr_bad_not⟩ := hnot
        by_cases hτ_ge : 0 ≤ τ_end
        · rw [Set.uIcc_of_le hτ_ge] at hr_bad_mem
          let B_bad : Set ℝ := {r ∈ Icc 0 τ_end | flow r Z₀ ∉ U_eq_raw}
          have hB_closed : IsClosed B_bad :=
            isClosed_Icc.inter (hUeq_open.isClosed_compl.preimage hflow_cont)
          have hB_ne : B_bad.Nonempty := ⟨r_bad, hr_bad_mem, hr_bad_not⟩
          have hB_bdd : BddBelow B_bad := ⟨0, fun r hr => hr.1.1⟩
          let s_star : ℝ := sInf B_bad
          have hs_mem : s_star ∈ B_bad := hB_closed.csInf_mem hB_ne hB_bdd
          have hs_sub : Set.uIcc 0 s_star ⊆ Set.uIcc 0 τ_end := by
            rw [Set.uIcc_of_le hs_mem.1.1, Set.uIcc_of_le hτ_ge]
            exact Icc_subset_Icc_right hs_mem.1.2
          have hs_pos : 0 < s_star := by
            refine lt_of_le_of_ne hs_mem.1.1 ?_
            intro h0; apply hs_mem.2; rw [← h0]; exact hK_Ueq hZ0_K
          have hlt_in : ∀ r ∈ Ico 0 s_star, flow r Z₀ ∈ U_eq_raw := by
            intro r hr
            by_contra hr_not
            have : s_star ≤ r := csInf_le hB_bdd ⟨⟨hr.1, le_trans hr.2.le hs_mem.1.2⟩, hr_not⟩
            linarith [hr.2]
          -- By continuity of inner products and frame norm up to `s_star`, `flow s_star Z₀ ∈ K_state ⊆ U_eq_raw`!
          have hnorm_cont : Continuous (fun r : ℝ =>
              ∑ b : Fin 4, ∑ ν : Fin 4, (state20Frame (flow r Z₀) b ν) ^ 2) :=
            continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun ν _ =>
              (((state20FrameComp b ν).continuous.comp hflow_cont).pow 2)
          have hnorm_le_lt : ∀ r ∈ Ioo 0 s_star,
              ∑ b : Fin 4, ∑ ν : Fin 4, (state20Frame (flow r Z₀) b ν) ^ 2 ≤ R_sq := by
            intro r hr
            have hr_u : r ∈ Set.uIcc 0 τ_end :=
              hs_sub (by rw [Set.uIcc_of_le hs_mem.1.1]; exact ⟨hr.1.le, hr.2.le⟩)
            exact (horth_of_in_Ueq r hr_u fun t ht => by
              rw [Set.uIcc_of_le hr.1.le] at ht
              exact hlt_in t ⟨ht.1, lt_of_le_of_lt ht.2 hr.2⟩).2.2
          have hlim_le : ∑ b : Fin 4, ∑ ν : Fin 4, (state20Frame (flow s_star Z₀) b ν) ^ 2 ≤ R_sq := by
            let r_seq : ℕ → ℝ := fun n => s_star - s_star / ((n : ℝ) + 2)
            have hr_tend : Tendsto r_seq atTop (nhds s_star) := by
              have hdiv : Tendsto (fun n : ℕ => s_star / ((n : ℝ) + 2)) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub hdiv
            refine le_of_tendsto (hnorm_cont.continuousAt.tendsto.comp hr_tend)
              (Eventually.of_forall fun n => hnorm_le_lt (r_seq n) ?_)
            dsimp only [r_seq]
            have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hdiv_pos : 0 < s_star / ((n : ℝ) + 2) := div_pos hs_pos (by linarith)
            have hdiv_lt : s_star / ((n : ℝ) + 2) < s_star :=
              div_lt_self hs_pos (by linarith)
            exact ⟨by linarith, by linarith⟩
          have hs_in_K : flow s_star Z₀ ∈ K_state :=
            ⟨hpos_in_K s_star (hs_sub Set.right_mem_uIcc), hlim_le⟩
          exact hs_mem.2 (hK_Ueq hs_in_K)
        · push Not at hτ_ge
          rw [Set.uIcc_of_ge hτ_ge.le] at hr_bad_mem
          let B_bad : Set ℝ := {r ∈ Icc τ_end 0 | flow r Z₀ ∉ U_eq_raw}
          have hB_closed : IsClosed B_bad :=
            isClosed_Icc.inter (hUeq_open.isClosed_compl.preimage hflow_cont)
          have hB_ne : B_bad.Nonempty := ⟨r_bad, hr_bad_mem, hr_bad_not⟩
          have hB_bdd : BddAbove B_bad := ⟨0, fun r hr => hr.1.2⟩
          let s_star : ℝ := sSup B_bad
          have hs_mem : s_star ∈ B_bad := hB_closed.csSup_mem hB_ne hB_bdd
          have hs_sub : Set.uIcc 0 s_star ⊆ Set.uIcc 0 τ_end := by
            rw [Set.uIcc_of_ge hs_mem.1.2, Set.uIcc_of_ge hτ_ge.le]
            exact Icc_subset_Icc_left hs_mem.1.1
          have hs_neg : s_star < 0 := by
            refine lt_of_le_of_ne hs_mem.1.2 ?_
            intro h0; apply hs_mem.2; rw [h0]; exact hK_Ueq hZ0_K
          have hgt_in : ∀ r ∈ Ioc s_star 0, flow r Z₀ ∈ U_eq_raw := by
            intro r hr
            by_contra hr_not
            have : r ≤ s_star := le_csSup hB_bdd ⟨⟨le_trans hs_mem.1.1 hr.1.le, hr.2⟩, hr_not⟩
            linarith [hr.1]
          have hnorm_cont : Continuous (fun r : ℝ =>
              ∑ b : Fin 4, ∑ ν : Fin 4, (state20Frame (flow r Z₀) b ν) ^ 2) :=
            continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun ν _ =>
              (((state20FrameComp b ν).continuous.comp hflow_cont).pow 2)
          have hnorm_le_gt : ∀ r ∈ Ioo s_star 0,
              ∑ b : Fin 4, ∑ ν : Fin 4, (state20Frame (flow r Z₀) b ν) ^ 2 ≤ R_sq := by
            intro r hr
            have hr_u : r ∈ Set.uIcc 0 τ_end :=
              hs_sub (by rw [Set.uIcc_of_ge hs_mem.1.2]; exact ⟨hr.1.le, hr.2.le⟩)
            exact (horth_of_in_Ueq r hr_u fun t ht => by
              rw [Set.uIcc_of_ge hr.2.le] at ht
              exact hgt_in t ⟨lt_of_lt_of_le hr.1 ht.1, ht.2⟩).2.2
          have hlim_le : ∑ b : Fin 4, ∑ ν : Fin 4, (state20Frame (flow s_star Z₀) b ν) ^ 2 ≤ R_sq := by
            let r_seq : ℕ → ℝ := fun n => s_star - s_star / ((n : ℝ) + 2)
            have hr_tend : Tendsto r_seq atTop (nhds s_star) := by
              have hdiv : Tendsto (fun n : ℕ => s_star / ((n : ℝ) + 2)) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub hdiv
            refine le_of_tendsto (hnorm_cont.continuousAt.tendsto.comp hr_tend)
              (Eventually.of_forall fun n => hnorm_le_gt (r_seq n) ?_)
            dsimp only [r_seq]
            have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hneg_pos : 0 < - s_star := neg_pos.mpr hs_neg
            have hdiv_pos : 0 < (- s_star) / ((n : ℝ) + 2) := div_pos hneg_pos (by linarith)
            have hdiv_lt : (- s_star) / ((n : ℝ) + 2) < - s_star :=
              div_lt_self hneg_pos (by linarith)
            have heq_div : s_star - s_star / ((n : ℝ) + 2) = s_star + (- s_star) / ((n : ℝ) + 2) := by ring
            exact ⟨by linarith, by linarith⟩
          have hs_in_K : flow s_star Z₀ ∈ K_state :=
            ⟨hpos_in_K s_star (hs_sub Set.right_mem_uIcc), hlim_le⟩
          exact hs_mem.2 (hK_Ueq hs_in_K)
      intro τ hτ
      have hsub_τ : Set.uIcc 0 τ ⊆ Set.uIcc 0 τ_end :=
        Set.uIcc_subset_uIcc_left hτ
      have hres := horth_of_in_Ueq τ hτ fun r hr => hall_in_Ueq r (hsub_τ hr)
      exact ⟨hres.2, hres.1⟩
    -- Assemble all properties of `E`.
    have hE_orth : ∀ z ∈ U_box, (E z)ᵀ * g z * E z = etaMat4 := by
      intro z hz
      have h1 := (hseg_props z hz (z 0 - u₀) Set.right_mem_uIcc).2
      ext a b
      have hmul : ((E z)ᵀ * g z * E z) a b =
          dotProduct (fun μ => E z μ a) ((g z).mulVec (fun ν => E z ν b)) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
          Fin.sum_univ_four]; ring
      have hpos_z : state20Pos (flow (z 0 - u₀) (Z_init (spatialPart4 z))) = z := by
        rw [hflow_pos]
        dsimp only [Z_init]; rw [state20Pos_mkState20]
        ext ν; fin_cases ν <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [hmul]
      have h2 := h1 a b
      rw [hpos_z] at h2
      simpa [E, etaMat4, minkowskiMetric4] using h2
    have hE_col0 : ∀ z ∈ U_box, ∀ μ : Fin 4, E z μ 0 = if μ = 0 then 1 else 0 := by
      intro z _ μ
      dsimp only [E]
      rw [hflow_col0, state20Frame_mkState20]
      simp [initFrame, e₀]
    have hE_row0 : ∀ z ∈ U_box, ∀ a : Fin 4, E z 0 a = if a = 0 then 1 else 0 := by
      intro z hz a
      have h1 := hseg_props z hz (z 0 - u₀) Set.right_mem_uIcc
      have hpos_z : state20Pos (flow (z 0 - u₀) (Z_init (spatialPart4 z))) = z := by
        rw [hflow_pos]
        dsimp only [Z_init]; rw [state20Pos_mkState20]
        ext ν; fin_cases ν <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      have hcol0_z : state20Frame (flow (z 0 - u₀) (Z_init (spatialPart4 z))) 0 = e₀ := by
        ext μ; exact hE_col0 z hz μ
      exact (hapriori z (hU_sub_K hz)
        (state20Frame (flow (z 0 - u₀) (Z_init (spatialPart4 z))))
        hcol0_z (by simpa [hpos_z] using h1.2)).1 a
    have hE_ode_seg : ∀ z ∈ U_box, ∀ a μ : Fin 4, ∀ τ ∈ Set.uIcc (0 : ℝ) (z 0 - u₀),
        HasDerivAt (fun s => E (mkSpacetimePt4 (u₀ + s) (spatialPart4 z)) μ a)
          (- ∑ β : Fin 4,
              christoffel4 g (mkSpacetimePt4 (u₀ + τ) (spatialPart4 z)) μ 0 β *
                E (mkSpacetimePt4 (u₀ + τ) (spatialPart4 z)) β a) τ := by
      intro z hz a μ τ hτ
      have hfn : (fun s : ℝ => E (mkSpacetimePt4 (u₀ + s) (spatialPart4 z)) μ a) =
          fun s => state20FrameComp a μ (flow s (Z_init (spatialPart4 z))) := by
        funext s
        change state20Frame (flow ((u₀ + s) - u₀) (Z_init (spatialPart4 z))) a μ =
          state20Frame (flow s (Z_init (spatialPart4 z))) a μ
        rw [add_sub_cancel_left]
      rw [hfn]
      have hd1 := (state20FrameComp a μ).hasFDerivAt.comp_hasDerivAt τ
        (hflow_ode τ (Z_init (spatialPart4 z)))
      have hZτ_K : flow τ (Z_init (spatialPart4 z)) ∈ K_state := (hseg_props z hz τ hτ).1
      have hcol0_τ : state20Frame (flow τ (Z_init (spatialPart4 z))) 0 = e₀ := by
        ext ν
        rw [hflow_col0, state20Frame_mkState20]
        simp [initFrame, e₀]
      have hpos_τ : state20Pos (flow τ (Z_init (spatialPart4 z))) =
          mkSpacetimePt4 (u₀ + τ) (spatialPart4 z) := by
        rw [hflow_pos]
        dsimp only [Z_init]; rw [state20Pos_mkState20]
        ext ν; fin_cases ν <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [hVext_eq_spray _ (hK_Ueq hZτ_K) hcol0_τ] at hd1
      have hval : state20FrameComp a μ (geodesicFrameSpray20 g (flow τ (Z_init (spatialPart4 z)))) =
          - ∑ β : Fin 4, christoffel4 g (mkSpacetimePt4 (u₀ + τ) (spatialPart4 z)) μ 0 β *
              E (mkSpacetimePt4 (u₀ + τ) (spatialPart4 z)) β a := by
        change state20Frame (geodesicFrameSpray20 g (flow τ (Z_init (spatialPart4 z)))) a μ = _
        dsimp only [geodesicFrameSpray20]
        rw [state20Frame_mkState20, hpos_τ, hcol0_τ]
        have heq_E : ∀ β : Fin 4,
            state20Frame (flow τ (Z_init (spatialPart4 z))) a β =
              E (mkSpacetimePt4 (u₀ + τ) (spatialPart4 z)) β a := by
          intro β; dsimp only [E]
          simp [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
        simp_rw [heq_E]
        simp [e₀, Fin.sum_univ_four]
      rwa [hval] at hd1
    have hE_pderiv0 : ∀ z ∈ U_box, ∀ α a : Fin 4,
        pderivE4 0 (fun q => E q α a) z =
          - ∑ β : Fin 4, christoffel4 g z α 0 β * E z β a := by
      intro z hz α a
      have hdiff : DifferentiableAt ℝ (fun q => E q α a) z :=
        ((hE_cd α a).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
      have hline : HasDerivAt (fun s : ℝ => mkSpacetimePt4 (u₀ + s) (spatialPart4 z))
          (basisE4 0) (z 0 - u₀) := by
        have hrw : (fun s : ℝ => mkSpacetimePt4 (u₀ + s) (spatialPart4 z)) =
            fun s => mkSpacetimePt4 u₀ (spatialPart4 z) + s • basisE4 0 := by
          funext s; ext ν; fin_cases ν <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
        rw [hrw]
        simpa using ((hasDerivAt_id (z 0 - u₀)).smul_const (basisE4 0)).const_add
          (mkSpacetimePt4 u₀ (spatialPart4 z))
      have hpt : mkSpacetimePt4 (u₀ + (z 0 - u₀)) (spatialPart4 z) = z := by
        rw [add_sub_cancel, mkSpacetimePt4_eta]
      have hd_lhs : HasDerivAt (fun s : ℝ => E (mkSpacetimePt4 (u₀ + s) (spatialPart4 z)) α a)
          (pderivE4 0 (fun q => E q α a) z) (z 0 - u₀) := by
        have hf : HasFDerivAt (fun q => E q α a) (fderiv ℝ (fun q => E q α a) z)
            (mkSpacetimePt4 (u₀ + (z 0 - u₀)) (spatialPart4 z)) := by
          rw [hpt]; exact hdiff.hasFDerivAt
        exact hf.comp_hasDerivAt (z 0 - u₀) hline
      have hd_rhs := hE_ode_seg z hz a α (z 0 - u₀) Set.right_mem_uIcc
      rw [hpt] at hd_rhs
      exact hd_lhs.unique hd_rhs
    have hE_u0 : ∀ z ∈ U_box, ∀ a μ : Fin 4,
        E (mkSpacetimePt4 u₀ (spatialPart4 z)) μ a = initFrame (spatialPart4 z) a μ := by
      intro z _ a μ
      dsimp only [E]
      simp [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, hflow_zero, Z_init]
    exact ⟨E, hE_cd, hE_orth, hE_col0, hE_row0, hE_pderiv0, hE_u0, hE_ode_seg⟩
  obtain ⟨E₁, hE₁_cd, hE₁_orth, hE₁_col0, hE₁_row0, hE₁_pd0, hE₁_u0, hE₁_seg⟩ :=
    hbuild g₁ hg₁_cd hg₁_lor hg₁_sync
  obtain ⟨E₂, hE₂_cd, hE₂_orth, hE₂_col0, hE₂_row0, hE₂_pd0, hE₂_u0, hE₂_seg⟩ :=
    hbuild g₂ hg₂_cd hg₂_lor hg₂_sync
  refine ⟨E₁, E₂, hE₁_cd, hE₂_cd,
    fun z hz => ⟨hE₁_orth z hz, hE₂_orth z hz⟩,
    fun z hz μ => ⟨hE₁_col0 z hz μ, hE₂_col0 z hz μ⟩,
    fun z hz a => ⟨hE₁_row0 z hz a, hE₂_row0 z hz a⟩,
    fun z hz α a => ⟨hE₁_pd0 z hz α a, hE₂_pd0 z hz α a⟩,
    ?_⟩
  -- Prove `E₁ z = E₂ z` for all `z ∈ U_box` with `z 0 < u₀ + δ_W` by Grönwall on `‖ΔE(u₀ + τ, x)‖²`!
  intro z hz hz_low
  let x := spatialPart4 z
  let τ_end := z 0 - u₀
  have hseg_low : ∀ s ∈ Set.uIcc (0 : ℝ) τ_end,
      mkSpacetimePt4 (u₀ + s) x ∈ U_box ∧ u₀ + s < u_eq := by
    intro s hs
    have hmem : mkSpacetimePt4 (u₀ + s) x ∈ U_box := by
      apply hU_vert z hz (u₀ + s)
      rw [Set.mem_uIcc] at hs ⊢
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by linarith, by linarith⟩
      · right; exact ⟨by linarith, by linarith⟩
    refine ⟨hmem, hlow_lt _ hmem ?_⟩
    rw [mkSpacetimePt4_zero]
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hΓ_eq : ∀ s ∈ Set.uIcc (0 : ℝ) τ_end, ∀ μ β : Fin 4,
      christoffel4 g₂ (mkSpacetimePt4 (u₀ + s) x) μ 0 β =
        christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) μ 0 β := by
    intro s hs μ β
    let q := mkSpacetimePt4 (u₀ + s) x
    have hq_U : q ∈ U_box := (hseg_low s hs).1
    have hq_W : q ∈ W_ext := hK_sub_W (hU_sub_K hq_U)
    have hq_lt : q 0 < u_eq := (hseg_low s hs).2
    have hopen_low : IsOpen {w : SpacetimePt4 | w ∈ W_ext ∧ w 0 < u_eq} :=
      hW_open.inter (isOpen_lt (coordCLM4 0).continuous continuous_const)
    have hev_g : g₂ =ᶠ[nhds q] g₁ := by
      filter_upwards [hopen_low.mem_nhds ⟨hq_W, hq_lt⟩] with w hw
      exact hg_eq_low w hw.1 hw.2
    have hpd_eq : ∀ γ α' β' : Fin 4,
        pderivE4 γ (fun w => g₂ w α' β') q = pderivE4 γ (fun w => g₁ w α' β') q := by
      intro γ α' β'
      have hev_e : (fun w => g₂ w α' β') =ᶠ[nhds q] (fun w => g₁ w α' β') :=
        hev_g.mono fun w hw => congrFun (congrFun hw α') β'
      unfold pderivE4
      rw [hev_e.fderiv_eq]
    unfold christoffel4
    have hinv_eq : (g₂ q)⁻¹ = (g₁ q)⁻¹ := congrArg Inv.inv (hg_eq_low q hq_W hq_lt)
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun σ _ => ?_)
    rw [congrFun (congrFun hinv_eq μ) σ, hpd_eq 0 β σ, hpd_eq β 0 σ, hpd_eq σ 0 β]
  have hinit_eq : ∀ a μ : Fin 4,
      E₁ (mkSpacetimePt4 u₀ x) μ a = E₂ (mkSpacetimePt4 u₀ x) μ a := by
    intro a μ
    rw [hE₁_u0 z hz a μ, hE₂_u0 z hz a μ]
    have hq₀ := hseg_low 0 Set.left_mem_uIcc
    have hg₀ : g₂ (mkSpacetimePt4 u₀ x) = g₁ (mkSpacetimePt4 u₀ x) :=
      hg_eq_low _ (hK_sub_W (hU_sub_K (by simpa using hq₀.1))) (by simpa using hq₀.2)
    have hH₀ : admSpatialBlock4 g₂ (mkSpacetimePt4 u₀ x) =
        admSpatialBlock4 g₁ (mkSpacetimePt4 u₀ x) := by
      ext i j; simp [admSpatialBlock4, hg₀]
    dsimp only [x] at hH₀ ⊢
    rw [hH₀]
  -- Linear ODE uniqueness for `a : Fin 4`: `f_μ(s) := E₁(u₀+s, x)_{μ a} - E₂(u₀+s, x)_{μ a}`
  -- satisfies `f_μ(0) = 0` and `f_μ'(s) = - ∑ β, Γ₁(u₀+s, x)^μ_{0 β} f_β(s)` on `uIcc 0 τ_end`.
  ext μ a
  let f : Fin 4 → ℝ → ℝ := fun ν s =>
    E₁ (mkSpacetimePt4 (u₀ + s) x) ν a - E₂ (mkSpacetimePt4 (u₀ + s) x) ν a
  let φ_sq : ℝ → ℝ := fun s => ∑ ν : Fin 4, (f ν s) ^ 2
  have hφ0 : φ_sq 0 = 0 := by
    dsimp only [φ_sq, f]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have h0 : E₁ (mkSpacetimePt4 (u₀ + 0) x) ν a - E₂ (mkSpacetimePt4 (u₀ + 0) x) ν a = 0 := by
      rw [add_zero, hinit_eq a ν, sub_self]
    rw [h0]; norm_num
  have hdf : ∀ ν : Fin 4, ∀ s ∈ Set.uIcc (0 : ℝ) τ_end,
      HasDerivAt (f ν)
        (- ∑ β : Fin 4, christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β * f β s) s := by
    intro ν s hs
    have hd1 := hE₁_seg z hz a ν s hs
    have hd2 := hE₂_seg z hz a ν s hs
    have hsub := hd1.fun_sub hd2
    convert hsub using 1
    dsimp only [f, x] at hΓ_eq ⊢
    simp_rw [hΓ_eq s hs ν]
    simp only [Fin.sum_univ_four]
    ring
  -- Continuous bound `M_Γ` on `|christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β|` over `uIcc 0 τ_end`.
  have hΓ_cont_s : ∀ ν β : Fin 4,
      ContinuousOn (fun s : ℝ => |christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β|)
        (Set.uIcc (0 : ℝ) τ_end) := by
    intro ν β
    have hinv : ∀ α' β' : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g₁ p)⁻¹ α' β') W_ext :=
      contDiffOn_inv_matrix4 hg₁_cd fun p hp => ne_of_lt (hg₁_lor.det_neg p hp)
    have hdg : ∀ γ α' β' : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 γ (fun q => g₁ q α' β')) W_ext :=
      fun γ α' β' => contDiffOn_infty.mpr fun m =>
        contDiffOn_pderivE4 hW_open (n := m) ((hg₁_cd α' β').of_le (by simp)) γ
    have hΓ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => christoffel4 g₁ p ν 0 β) W_ext := by
      unfold christoffel4
      refine (contDiffOn_const (c := (1 / 2 : ℝ))).mul (ContDiffOn.sum fun σ _ => ?_)
      exact (hinv ν σ).mul (((hdg 0 β σ).add (hdg β 0 σ)).sub (hdg σ 0 β))
    have hline_cont : Continuous (fun s : ℝ => mkSpacetimePt4 (u₀ + s) x) := by
      have hrw : (fun s : ℝ => mkSpacetimePt4 (u₀ + s) x) =
          fun s => mkSpacetimePt4 u₀ x + s • basisE4 0 := by
        funext s; ext κ; fin_cases κ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [hrw]; exact continuous_const.add (continuous_id.smul continuous_const)
    exact ((hΓ_cd.continuousOn.comp hline_cont.continuousOn
      fun s hs => hK_sub_W (hU_sub_K (hseg_low s hs).1))).abs
  obtain ⟨B_Γ, hB_Γ⟩ := isCompact_uIcc (a := (0 : ℝ)) (b := τ_end).exists_bound_of_continuousOn
    (continuousOn_finsetSum (Finset.univ : Finset (Fin 4)) fun ν _ =>
      continuousOn_finsetSum (Finset.univ : Finset (Fin 4)) fun β _ => hΓ_cont_s ν β)
  let K_G : ℝ := 2 * (max B_Γ 0 + 1)
  have hKG_pos : 0 < K_G := by positivity
  let dφ : ℝ → ℝ := fun s =>
    ∑ ν : Fin 4, 2 * f ν s *
      (- ∑ β : Fin 4, christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β * f β s)
  have hdφ : ∀ s ∈ Set.uIcc (0 : ℝ) τ_end,
      HasDerivAt φ_sq (dφ s) s ∧ |dφ s| ≤ K_G * φ_sq s := by
    intro s hs
    refine ⟨?_, ?_⟩
    · dsimp only [φ_sq, dφ]
      refine HasDerivAt.fun_sum fun ν _ => ?_
      have hm := (hdf ν s hs).fun_mul (hdf ν s hs)
      convert hm using 1
      · funext r; exact sq (f ν r)
      · ring
    · have hsum_nn : 0 ≤ ∑ ν : Fin 4, ∑ β : Fin 4,
          |christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsum_Γ : (∑ ν : Fin 4, ∑ β : Fin 4,
          |christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β|) ≤ max B_Γ 0 := by
        have hb := hB_Γ s hs
        rw [Real.norm_of_nonneg hsum_nn] at hb
        exact le_trans hb (le_max_left _ _)
      dsimp only [dφ]
      calc |∑ ν : Fin 4, 2 * f ν s *
              (- ∑ β : Fin 4, christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β * f β s)|
          ≤ ∑ ν : Fin 4, ∑ β : Fin 4,
              |christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β| * (2 * |f ν s| * |f β s|) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ν _ => ?_)
            rw [abs_mul, abs_neg, abs_mul]
            have h2abs : |(2 : ℝ)| = 2 := by norm_num
            rw [h2abs]
            calc 2 * |f ν s| * |∑ β : Fin 4, christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β * f β s|
                ≤ 2 * |f ν s| * ∑ β : Fin 4,
                    |christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β| * |f β s| := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
                  rw [abs_mul]
              _ = ∑ β : Fin 4,
                    |christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β| * (2 * |f ν s| * |f β s|) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
        _ ≤ ∑ ν : Fin 4, ∑ β : Fin 4,
              |christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β| * (2 * φ_sq s) := by
            refine Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun β _ =>
              mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hν : (f ν s) ^ 2 ≤ φ_sq s :=
              Finset.single_le_sum (f := fun k => (f k s) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ ν)
            have hβ : (f β s) ^ 2 ≤ φ_sq s :=
              Finset.single_le_sum (f := fun k => (f k s) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ β)
            nlinarith [sq_nonneg (|f ν s| - |f β s|), sq_abs (f ν s), sq_abs (f β s)]
        _ = (∑ ν : Fin 4, ∑ β : Fin 4,
              |christoffel4 g₁ (mkSpacetimePt4 (u₀ + s) x) ν 0 β|) * (2 * φ_sq s) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ K_G * φ_sq s := by
            have hφ_nn : 0 ≤ φ_sq s := Finset.sum_nonneg fun _ _ => sq_nonneg _
            dsimp only [K_G]; nlinarith
  have hφ_end : φ_sq τ_end = 0 := by
    have hφ_nn : ∀ s : ℝ, 0 ≤ φ_sq s := fun s => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp_d : ∀ (c s : ℝ), HasDerivAt (fun r : ℝ => Real.exp (c * r)) (c * Real.exp (c * s)) s := by
      intro c s
      have h1 : HasDerivAt (fun r : ℝ => c * r) c s := by simpa using (hasDerivAt_id s).const_mul c
      simpa [mul_comm] using h1.exp
    by_cases hτ : 0 ≤ τ_end
    · let Ψ : ℝ → ℝ := fun s => Real.exp (- K_G * s) * φ_sq s
      have hΨ_cont : ContinuousOn Ψ (Icc 0 τ_end) := by
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
        intro s hs
        exact (hdφ s (by rwa [Set.uIcc_of_le hτ])).1.continuousAt.continuousWithinAt
      have hΨ_anti : AntitoneOn Ψ (Icc 0 τ_end) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ_end) hΨ_cont
          (fun s hs => by
            rw [interior_Icc] at hs
            exact ((hexp_d (- K_G) s).mul
              (hdφ s (by rw [Set.uIcc_of_le hτ]; exact ⟨hs.1.le, hs.2.le⟩)).1).hasDerivWithinAt)
          (fun s hs => by
            rw [interior_Icc] at hs
            have hbd := (hdφ s (by rw [Set.uIcc_of_le hτ]; exact ⟨hs.1.le, hs.2.le⟩)).2
            have hd_le : dφ s ≤ K_G * φ_sq s := (abs_le.mp hbd).2
            have hexp_pos : 0 < Real.exp (- K_G * s) := Real.exp_pos _
            nlinarith)
      have hle0 : Ψ τ_end ≤ Ψ 0 := hΨ_anti ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
      have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hφ0]
      rw [hΨ0] at hle0
      have hge0 : 0 ≤ Ψ τ_end := mul_nonneg (Real.exp_pos _).le (hφ_nn τ_end)
      have hΨ_eq0 : Real.exp (- K_G * τ_end) * φ_sq τ_end = 0 := le_antisymm hle0 hge0
      exact (mul_eq_zero.mp hΨ_eq0).resolve_left (Real.exp_ne_zero _)
    · push Not at hτ
      let Ψ : ℝ → ℝ := fun s => Real.exp (K_G * s) * φ_sq s
      have hΨ_cont : ContinuousOn Ψ (Icc τ_end 0) := by
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
        intro s hs
        exact (hdφ s (by rwa [Set.uIcc_of_ge hτ.le])).1.continuousAt.continuousWithinAt
      have hΨ_mono : MonotoneOn Ψ (Icc τ_end 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ_end 0) hΨ_cont
          (fun s hs => by
            rw [interior_Icc] at hs
            exact ((hexp_d K_G s).mul
              (hdφ s (by rw [Set.uIcc_of_ge hτ.le]; exact ⟨hs.1.le, hs.2.le⟩)).1).hasDerivWithinAt)
          (fun s hs => by
            rw [interior_Icc] at hs
            have hbd := (hdφ s (by rw [Set.uIcc_of_ge hτ.le]; exact ⟨hs.1.le, hs.2.le⟩)).2
            have hd_ge : - (K_G * φ_sq s) ≤ dφ s := (abs_le.mp hbd).1
            have hexp_pos : 0 < Real.exp (K_G * s) := Real.exp_pos _
            nlinarith)
      have hle0 : Ψ τ_end ≤ Ψ 0 := hΨ_mono ⟨le_rfl, hτ.le⟩ ⟨hτ.le, le_rfl⟩ hτ.le
      have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hφ0]
      rw [hΨ0] at hle0
      have hge0 : 0 ≤ Ψ τ_end := mul_nonneg (Real.exp_pos _).le (hφ_nn τ_end)
      have hΨ_eq0 : Real.exp (K_G * τ_end) * φ_sq τ_end = 0 := le_antisymm hle0 hge0
      exact (mul_eq_zero.mp hΨ_eq0).resolve_left (Real.exp_ne_zero _)
  have hf_zero : f μ τ_end = 0 := by
    have hle : (f μ τ_end) ^ 2 ≤ φ_sq τ_end :=
      Finset.single_le_sum (f := fun k => (f k τ_end) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    rw [hφ_end] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hpt : mkSpacetimePt4 (u₀ + τ_end) x = z := by
    dsimp only [τ_end, x]; rw [add_sub_cancel, mkSpacetimePt4_eta]
  have hsub0 : E₁ z μ a - E₂ z μ a = 0 := by
    simpa [f, hpt] using hf_zero
  exact sub_eq_zero.mp hsub0

/-- Standard 4D Minkowski metric `minkowskiMetric4` satisfies `IsLorentzianMetric4` on `univ`,
and `(minkowskiMetric4 0)⁻¹ = etaMat4`. -/
private lemma isLorentzianMetric4_minkowskiMetric4_univ :
    IsLorentzianMetric4 minkowskiMetric4 Set.univ ∧
    (minkowskiMetric4 0)⁻¹ = etaMat4 ∧
    etaMat4 * etaMat4 = 1 := by
  have hη_sq : etaMat4 * etaMat4 = 1 := by
    ext a b
    dsimp only [etaMat4, minkowskiMetric4]
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hab : a = b
    · subst hab; fin_cases a <;> simp
    · simp [hab]
  have hinv : (minkowskiMetric4 0)⁻¹ = etaMat4 := by
    change etaMat4⁻¹ = etaMat4
    have hdet : etaMat4.det = -1 := by
      dsimp only [etaMat4, minkowskiMetric4]
      rw [Matrix.det_diagonal, Fin.prod_univ_four]
      norm_num
    have hu : IsUnit etaMat4.det := isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num)
    have hm := Matrix.nonsing_inv_mul etaMat4 hu
    calc etaMat4⁻¹ = etaMat4⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = etaMat4⁻¹ * (etaMat4 * etaMat4) := by rw [hη_sq]
      _ = (etaMat4⁻¹ * etaMat4) * etaMat4 := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * etaMat4 := by rw [hm]
      _ = etaMat4 := Matrix.one_mul _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hinv, hη_sq⟩
  · intro p _; dsimp only [minkowskiMetric4]; exact Matrix.isSymm_diagonal _
  · intro p _; dsimp only [minkowskiMetric4]; rw [Matrix.det_diagonal, Fin.prod_univ_four]; norm_num
  · intro p _
    refine ⟨fun μ => if μ = 0 then 1 else 0, ?_⟩
    simp [minkowskiMetric4, dotProduct, Matrix.mulVec]
  · intro p _
    let E3 : Matrix (Fin 4) (Fin 3) ℝ := fun μ i => if μ = spatialIdx4 i then 1 else 0
    refine ⟨E3, ?_⟩
    have hE1 : E3ᵀ * minkowskiMetric4 p * E3 = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [E3, minkowskiMetric4, spatialIdx4]
    rw [hE1, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_one], fun v hv => ?_⟩
    rw [Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Pi.star_apply, star_trivial]
    by_contra hle
    have hs : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 0 := by
      have q0 : v 0 * v 0 = v 0 ^ 2 := (sq (v 0)).symm
      have q1 : v 1 * v 1 = v 1 ^ 2 := (sq (v 1)).symm
      have q2 : v 2 * v 2 = v 2 ^ 2 := (sq (v 2)).symm
      linarith
    have h0 : v 0 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hs, sq_nonneg (v 1), sq_nonneg (v 2)]) (sq_nonneg _))
    have h1 : v 1 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hs, sq_nonneg (v 0), sq_nonneg (v 2)]) (sq_nonneg _))
    have h2 : v 2 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hs, sq_nonneg (v 0), sq_nonneg (v 1)]) (sq_nonneg _))
    apply hv; ext i; fin_cases i <;> assumption

/-- Dual coframe matrix `ω(z) = η E(z)ᵀ g(z)` of an orthonormal frame `E`. -/
private def syncCoframe4 (g : Sym2Field4) (E : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) : Matrix (Fin 4) (Fin 4) ℝ :=
  etaMat4 * (E z)ᵀ * g z

/-- Ricci rotation coefficients `γ(z)^c_{a b} = ω(z)^c_α E(z)^μ_a (∂_μ E^α_b + Γ^α_{μ β} E^β_b)`. -/
private def syncRotCoeff4 (g : Sym2Field4) (E : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) (c a b : Fin 4) : ℝ :=
  ∑ α : Fin 4, syncCoframe4 g E z c α *
    ∑ μ : Fin 4, E z μ a *
      (pderivE4 μ (fun q => E q α b) z + ∑ β : Fin 4, christoffel4 g z α μ β * E z β b)

/-- Frame-projected `(0, 4)` Riemann curvature components `R(z)_{a b c d}`. -/
private def syncFrameCurv4 (g : Sym2Field4) (E : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) (a b c d : Fin 4) : ℝ :=
  ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    E z τ a * E z σ b * E z α c * E z β d * riemannCov4 g z τ σ α β

/-- Frame-projected `(0, 5)` covariant derivative `(∇R)(z)_{f a b c d}`. -/
private def syncFrameCovCurv4 (g : Sym2Field4) (E : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) (f a b c d : Fin 4) : ℝ :=
  ∑ lam : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    E z lam f * E z τ a * E z σ b * E z α c * E z β d * covDerivRiemannCov4 g z lam τ σ α β

/-- Pure finite-sum algebraic expansion for the frame directional derivative of a `(0, 4)` tensor,
using ONLY `Finset.sum_comm` and 1-term `ring` (zero 4-fold `Fin.sum_univ_four`). -/
private lemma frame4_directional_algebra
    (Em : Fin 4 → Fin 4 → ℝ) (γf : Fin 4 → Fin 4 → ℝ) (Γf : Fin 4 → Fin 4 → ℝ)
    (T dT : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a b c d : Fin 4) :
    let R_val : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a' b' c' d' =>
      ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a' * Em σ b' * Em α c' * Em β d' * T τ σ α β
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (((∑ k : Fin 4, Em τ k * γf k a) - ∑ μ : Fin 4, Γf τ μ * Em μ a) *
          Em σ b * Em α c * Em β d * T τ σ α β +
       Em τ a * ((∑ k : Fin 4, Em σ k * γf k b) - ∑ μ : Fin 4, Γf σ μ * Em μ b) *
          Em α c * Em β d * T τ σ α β +
       Em τ a * Em σ b * ((∑ k : Fin 4, Em α k * γf k c) - ∑ μ : Fin 4, Γf α μ * Em μ c) *
          Em β d * T τ σ α β +
       Em τ a * Em σ b * Em α c *
          ((∑ k : Fin 4, Em β k * γf k d) - ∑ μ : Fin 4, Γf β μ * Em μ d) * T τ σ α β +
       Em τ a * Em σ b * Em α c * Em β d * dT τ σ α β)) =
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      Em τ a * Em σ b * Em α c * Em β d *
        (dT τ σ α β -
          ∑ μ : Fin 4,
            (Γf μ τ * T μ σ α β + Γf μ σ * T τ μ α β +
             Γf μ α * T τ σ μ β + Γf μ β * T τ σ α μ))) +
    ∑ k : Fin 4,
      (γf k a * R_val k b c d + γf k b * R_val a k c d +
       γf k c * R_val a b k d + γf k d * R_val a b c k) := by
  intro R_val
  -- 1D bilinear swap identity used at each of the 4 slots:
  have h1d : ∀ (a0 : Fin 4) (S : Fin 4 → ℝ),
      (∑ x : Fin 4, ((∑ k : Fin 4, Em x k * γf k a0) - ∑ μ : Fin 4, Γf x μ * Em μ a0) * S x) =
      (∑ k : Fin 4, γf k a0 * ∑ x : Fin 4, Em x k * S x) -
      ∑ x : Fin 4, Em x a0 * ∑ μ : Fin 4, Γf μ x * S μ := by
    intro a0 S
    have hA : (∑ x : Fin 4, (∑ k : Fin 4, Em x k * γf k a0) * S x) =
        ∑ k : Fin 4, γf k a0 * ∑ x : Fin 4, Em x k * S x := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    have hB : (∑ x : Fin 4, (∑ μ : Fin 4, Γf x μ * Em μ a0) * S x) =
        ∑ μ : Fin 4, Em μ a0 * ∑ x : Fin 4, Γf x μ * S x := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => by ring
    rw [← hA, ← hB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  -- Slot 1 (`τ`):
  have h1 :
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ k : Fin 4, Em τ k * γf k a) - ∑ μ : Fin 4, Γf τ μ * Em μ a) *
          Em σ b * Em α c * Em β d * T τ σ α β) =
      (∑ k : Fin 4, γf k a * R_val k b c d) -
      ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ τ * T μ σ α β) := by
    dsimp only [R_val]
    trans (∑ τ : Fin 4, ((∑ k : Fin 4, Em τ k * γf k a) - ∑ μ : Fin 4, Γf τ μ * Em μ a) *
        (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, Em σ b * Em α c * Em β d * T τ σ α β))
    · refine Finset.sum_congr rfl fun τ _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => by ring
    · rw [h1d a]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => congrArg (γf k a * ·) ?_
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => by ring
      · refine Finset.sum_congr rfl fun τ _ => ?_
        trans (Em τ a * ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ τ * T μ σ α β))
        · congr 1
          trans (∑ μ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              Em σ b * Em α c * Em β d * (Γf μ τ * T μ σ α β))
          · refine Finset.sum_congr rfl fun μ _ => ?_
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun β _ => by ring
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ => (Finset.mul_sum _ _ _).symm
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          ring1
  -- Slot 2 (`σ`):
  have h2 :
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * ((∑ k : Fin 4, Em σ k * γf k b) - ∑ μ : Fin 4, Γf σ μ * Em μ b) *
          Em α c * Em β d * T τ σ α β) =
      (∑ k : Fin 4, γf k b * R_val a k c d) -
      ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ σ * T τ μ α β) := by
    dsimp only [R_val]
    trans (∑ τ : Fin 4,
      ((∑ k : Fin 4, γf k b * ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          Em τ a * Em σ k * Em α c * Em β d * T τ σ α β) -
       (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ σ * T τ μ α β))))
    · refine Finset.sum_congr rfl fun τ _ => ?_
      trans (∑ σ : Fin 4, ((∑ k : Fin 4, Em σ k * γf k b) - ∑ μ : Fin 4, Γf σ μ * Em μ b) *
          (∑ α : Fin 4, ∑ β : Fin 4, Em τ a * Em α c * Em β d * T τ σ α β))
      · refine Finset.sum_congr rfl fun σ _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      · rw [h1d b]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => congrArg (γf k b * ·) ?_
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
        · refine Finset.sum_congr rfl fun σ _ => ?_
          trans (Em σ b * ∑ α : Fin 4, ∑ β : Fin 4,
              Em τ a * Em α c * Em β d * (∑ μ : Fin 4, Γf μ σ * T τ μ α β))
          · congr 1
            trans (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                Em τ a * Em α c * Em β d * (Γf μ σ * T τ μ α β))
            · refine Finset.sum_congr rfl fun μ _ => ?_
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
            ring1
    · rw [Finset.sum_sub_distrib, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  -- Slot 3 (`α`):
  have h3 :
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * ((∑ k : Fin 4, Em α k * γf k c) - ∑ μ : Fin 4, Γf α μ * Em μ c) *
          Em β d * T τ σ α β) =
      (∑ k : Fin 4, γf k c * R_val a b k d) -
      ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ α * T τ σ μ β) := by
    dsimp only [R_val]
    trans (∑ τ : Fin 4, ∑ σ : Fin 4,
      ((∑ k : Fin 4, γf k c * ∑ α : Fin 4, ∑ β : Fin 4,
          Em τ a * Em σ b * Em α k * Em β d * T τ σ α β) -
       (∑ α : Fin 4, ∑ β : Fin 4,
          Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ α * T τ σ μ β))))
    · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      trans (∑ α : Fin 4, ((∑ k : Fin 4, Em α k * γf k c) - ∑ μ : Fin 4, Γf α μ * Em μ c) *
          (∑ β : Fin 4, Em τ a * Em σ b * Em β d * T τ σ α β))
      · refine Finset.sum_congr rfl fun α _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
      · rw [h1d c]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => congrArg (γf k c * ·) ?_
          refine Finset.sum_congr rfl fun α _ => ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => by ring
        · refine Finset.sum_congr rfl fun α _ => ?_
          trans (Em α c * ∑ β : Fin 4,
              Em τ a * Em σ b * Em β d * (∑ μ : Fin 4, Γf μ α * T τ σ μ β))
          · congr 1
            trans (∑ μ : Fin 4, ∑ β : Fin 4, Em τ a * Em σ b * Em β d * (Γf μ α * T τ σ μ β))
            · refine Finset.sum_congr rfl fun μ _ => ?_
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun β _ => by ring
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun β _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
            ring1
    · simp_rw [Finset.sum_sub_distrib]
      congr 1
      trans (∑ τ : Fin 4, ∑ k : Fin 4, γf k c * ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          Em τ a * Em σ b * Em α k * Em β d * T τ σ α β)
      · refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  -- Slot 4 (`β`):
  have h4 :
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c *
          ((∑ k : Fin 4, Em β k * γf k d) - ∑ μ : Fin 4, Γf β μ * Em μ d) * T τ σ α β) =
      (∑ k : Fin 4, γf k d * R_val a b c k) -
      ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ β * T τ σ α μ) := by
    dsimp only [R_val]
    trans (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4,
      ((∑ k : Fin 4, γf k d * ∑ β : Fin 4,
          Em τ a * Em σ b * Em α c * Em β k * T τ σ α β) -
       (∑ β : Fin 4,
          Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ β * T τ σ α μ))))
    · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun α _ => ?_
      trans (∑ β : Fin 4, ((∑ k : Fin 4, Em β k * γf k d) - ∑ μ : Fin 4, Γf β μ * Em μ d) *
          (Em τ a * Em σ b * Em α c * T τ σ α β))
      · exact Finset.sum_congr rfl fun β _ => by ring
      · rw [h1d d]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => congrArg (γf k d * ·) ?_
          exact Finset.sum_congr rfl fun β _ => by ring
        · refine Finset.sum_congr rfl fun β _ => ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by ring
    · simp_rw [Finset.sum_sub_distrib]
      congr 1
      trans (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ k : Fin 4, γf k d * ∑ α : Fin 4, ∑ β : Fin 4,
          Em τ a * Em σ b * Em α c * Em β k * T τ σ α β)
      · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      · trans (∑ τ : Fin 4, ∑ k : Fin 4, γf k d * ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            Em τ a * Em σ b * Em α c * Em β k * T τ σ α β)
        · refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  conv_lhs => simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]
  have hrhs :
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d *
          (dT τ σ α β -
            ∑ μ : Fin 4,
              (Γf μ τ * T μ σ α β + Γf μ σ * T τ μ α β +
               Γf μ α * T τ σ μ β + Γf μ β * T τ σ α μ))) =
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d * dT τ σ α β) -
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ τ * T μ σ α β)) -
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ σ * T τ μ α β)) -
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ α * T τ σ μ β)) -
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        Em τ a * Em σ b * Em α c * Em β d * (∑ μ : Fin 4, Γf μ β * T τ σ α μ)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.sum_add_distrib]; ring
  rw [hrhs]
  conv_rhs => simp only [Finset.sum_add_distrib]
  ring

/-- **Single-Metric Parallel-Frame Cartan–Bianchi System (`sync_parallel_frame_cartan_bianchi`)**. -/
private lemma sync_parallel_frame_cartan_bianchi
    {W_ext U_box : Set SpacetimePt4} (hW_open : IsOpen W_ext) (hU_open : IsOpen U_box)
    (hU_sub_W : U_box ⊆ W_ext)
    {g : Sym2Field4}
    (hg_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) W_ext)
    (hg_vac : SatisfiesEinsteinVacuum4 g W_ext)
    {E : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hE_cd : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => E z μ a) U_box)
    (hE_orth : ∀ z ∈ U_box, (E z)ᵀ * g z * E z = etaMat4)
    (hE_col0 : ∀ z ∈ U_box, ∀ μ : Fin 4, E z μ 0 = if μ = 0 then 1 else 0)
    (hE_pd0 : ∀ z ∈ U_box, ∀ α a : Fin 4,
      pderivE4 0 (fun q => E q α a) z = - ∑ β : Fin 4, christoffel4 g z α 0 β * E z β a) :
    (∀ c a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => syncRotCoeff4 g E z c a b) U_box) ∧
    (∀ a b c d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => syncFrameCurv4 g E z a b c d) U_box) ∧
    (∀ z ∈ U_box, (g z)⁻¹ = E z * etaMat4 * (E z)ᵀ) ∧
    (∀ z ∈ U_box, ∀ α a : Fin 4,
      pderivE4 0 (fun q => E q α a) z = - ∑ c : Fin 4, E z α c * syncRotCoeff4 g E z c a 0) ∧
    (∀ z ∈ U_box, ∀ c a b : Fin 4,
      pderivE4 0 (fun q => syncRotCoeff4 g E q c a b) z =
        etaMat4 c c * syncFrameCurv4 g E z 0 a c b -
          ∑ d : Fin 4, syncRotCoeff4 g E z d a 0 * syncRotCoeff4 g E z c d b) ∧
    (∀ z ∈ U_box, ∀ a b c d : Fin 4,
      syncFrameCurv4 g E z a b c d = - syncFrameCurv4 g E z a b d c) ∧
    (∀ z ∈ U_box, ∀ f a b c d : Fin 4,
      (∑ lam : Fin 4, E z lam f * pderivE4 lam (fun q => syncFrameCurv4 g E q a b c d) z) =
        syncFrameCovCurv4 g E z f a b c d +
          ∑ k : Fin 4,
            (syncRotCoeff4 g E z k f a * syncFrameCurv4 g E z k b c d +
             syncRotCoeff4 g E z k f b * syncFrameCurv4 g E z a k c d +
             syncRotCoeff4 g E z k f c * syncFrameCurv4 g E z a b k d +
             syncRotCoeff4 g E z k f d * syncFrameCurv4 g E z a b c k)) ∧
    (∀ z ∈ U_box, ∀ f a b c d : Fin 4,
      syncFrameCovCurv4 g E z f a b c d +
        syncFrameCovCurv4 g E z c a b d f +
        syncFrameCovCurv4 g E z d a b f c = 0) ∧
    (∀ z ∈ U_box, ∀ a b d : Fin 4,
      ∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * syncFrameCovCurv4 g E z f a b c d = 0) := by
  have hlor : IsLorentzianMetric4 g W_ext := hg_vac.lorentzian
  obtain ⟨_, _, hη_sq⟩ := isLorentzianMetric4_minkowskiMetric4_univ
  have hinv_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g p)⁻¹ α β) W_ext :=
    contDiffOn_inv_matrix4 hg_cd fun p hp => ne_of_lt (hlor.det_neg p hp)
  have hdg_cd : ∀ κ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 κ (fun q => g q α β)) W_ext :=
    fun κ α β => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hW_open (n := m) ((hg_cd α β).of_le (by simp)) κ
  have hΓ_cd : ∀ ρ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => christoffel4 g p ρ α β) W_ext := by
    intro ρ α β; unfold christoffel4
    refine (contDiffOn_const (c := (1 / 2 : ℝ))).mul (ContDiffOn.sum fun σ _ => ?_)
    exact (hinv_cd ρ σ).mul (((hdg_cd α β σ).add (hdg_cd β α σ)).sub (hdg_cd σ α β))
  have hdΓ_cd : ∀ κ ρ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 κ (fun q => christoffel4 g q ρ α β)) W_ext :=
    fun κ ρ α β => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hW_open (n := m) ((hΓ_cd ρ α β).of_le (by simp)) κ
  have hriem_cd : ∀ ρ σ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => riemann4 g p ρ σ α β) W_ext := by
    intro ρ σ α β; unfold riemann4
    refine ((hdΓ_cd α ρ β σ).sub (hdΓ_cd β ρ α σ)).add (ContDiffOn.sum fun μ _ => ?_)
    exact ((hΓ_cd ρ α μ).mul (hΓ_cd μ β σ)).sub ((hΓ_cd ρ β μ).mul (hΓ_cd μ α σ))
  have hriemCov_cd : ∀ τ σ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => riemannCov4 g p τ σ α β) W_ext := by
    intro τ σ α β; unfold riemannCov4
    exact ContDiffOn.sum fun ρ _ => (hg_cd τ ρ).mul (hriem_cd ρ σ α β)
  have hdE_cd : ∀ μ α b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 μ (fun q => E q α b)) U_box :=
    fun μ α b => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hU_open (n := m) ((hE_cd α b).of_le (by simp)) μ
  have hω_cd : ∀ c α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => syncCoframe4 g E z c α) U_box := by
    intro c α
    have hexp : (fun z => syncCoframe4 g E z c α) = fun z =>
        ∑ σ : Fin 4, (∑ d : Fin 4, etaMat4 c d * E z σ d) * g z σ α := by
      funext z; simp [syncCoframe4, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hexp]
    exact ContDiffOn.sum fun σ _ =>
      (ContDiffOn.sum fun d _ => contDiffOn_const.mul (hE_cd σ d)).mul ((hg_cd σ α).mono hU_sub_W)
  have hγ_cd : ∀ c a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => syncRotCoeff4 g E z c a b) U_box := by
    intro c a b; unfold syncRotCoeff4
    refine ContDiffOn.sum fun α _ => (hω_cd c α).mul (ContDiffOn.sum fun μ _ => ?_)
    refine (hE_cd μ a).mul ((hdE_cd μ α b).add (ContDiffOn.sum fun β _ => ?_))
    exact ((hΓ_cd α μ β).mono hU_sub_W).mul (hE_cd β b)
  have hR_cd : ∀ a b c d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => syncFrameCurv4 g E z a b c d) U_box := by
    intro a b c d; unfold syncFrameCurv4
    refine ContDiffOn.sum fun τ _ => ContDiffOn.sum fun σ _ =>
      ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
    exact ((((hE_cd τ a).mul (hE_cd σ b)).mul (hE_cd α c)).mul (hE_cd β d)).mul
      ((hriemCov_cd τ σ α β).mono hU_sub_W)
  have hωE : ∀ z ∈ U_box, syncCoframe4 g E z * E z = 1 ∧ E z * syncCoframe4 g E z = 1 := by
    intro z hz
    have h1 : syncCoframe4 g E z * E z = 1 := by
      unfold syncCoframe4
      calc etaMat4 * (E z)ᵀ * g z * E z
          = etaMat4 * ((E z)ᵀ * g z * E z) := by simp only [Matrix.mul_assoc]
        _ = etaMat4 * etaMat4 := by rw [hE_orth z hz]
        _ = 1 := hη_sq
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hginv_E : ∀ z ∈ U_box, (g z)⁻¹ = E z * etaMat4 * (E z)ᵀ := by
    intro z hz
    have hg_inv := (g4_mul_inv_of_lorentzian hlor (hU_sub_W hz)).1
    have hprod : (E z * etaMat4 * (E z)ᵀ) * g z = 1 := by
      calc (E z * etaMat4 * (E z)ᵀ) * g z
          = E z * (etaMat4 * (E z)ᵀ * g z) := by simp only [Matrix.mul_assoc]
        _ = 1 := (hωE z hz).2
    calc (g z)⁻¹ = 1 * (g z)⁻¹ := (Matrix.one_mul _).symm
      _ = ((E z * etaMat4 * (E z)ᵀ) * g z) * (g z)⁻¹ := by rw [hprod]
      _ = (E z * etaMat4 * (E z)ᵀ) * (g z * (g z)⁻¹) := Matrix.mul_assoc _ _ _
      _ = (E z * etaMat4 * (E z)ᵀ) * 1 := by rw [hg_inv]
      _ = E z * etaMat4 * (E z)ᵀ := Matrix.mul_one _
  have hcov_frame_expand : ∀ z ∈ U_box, ∀ τ a b : Fin 4,
      (∑ μ : Fin 4, E z μ a *
        (pderivE4 μ (fun q => E q τ b) z + ∑ β : Fin 4, christoffel4 g z τ μ β * E z β b)) =
        ∑ c : Fin 4, E z τ c * syncRotCoeff4 g E z c a b := by
    intro z hz τ a b
    have hEω_entry : ∀ α : Fin 4,
        ∑ c : Fin 4, E z τ c * syncCoframe4 g E z c α = if τ = α then 1 else 0 := by
      intro α
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hωE z hz).2 τ) α
    unfold syncRotCoeff4
    trans (∑ α : Fin 4, (∑ c : Fin 4, E z τ c * syncCoframe4 g E z c α) *
      (∑ μ : Fin 4, E z μ a *
        (pderivE4 μ (fun q => E q α b) z + ∑ β : Fin 4, christoffel4 g z α μ β * E z β b)))
    · symm
      simp_rw [hEω_entry]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro α _ hne
        have h0 : (if τ = α then (1 : ℝ) else 0) = 0 := by simp [Ne.symm hne]
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ τ)).elim
    · simp only [Fin.sum_univ_four]; ring
  have hE_ode_γ : ∀ z ∈ U_box, ∀ α a : Fin 4,
      pderivE4 0 (fun q => E q α a) z = - ∑ c : Fin 4, E z α c * syncRotCoeff4 g E z c a 0 := by
    intro z hz α a
    have hpd_col0 : ∀ μ ν : Fin 4, pderivE4 μ (fun q => E q ν 0) z = 0 := by
      intro μ ν
      have hev : (fun q => E q ν 0) =ᶠ[nhds z] fun _ => (if ν = 0 then (1 : ℝ) else 0) := by
        filter_upwards [hU_open.mem_nhds hz] with q hq
        exact hE_col0 q hq ν
      unfold pderivE4; rw [hev.fderiv_eq]; simp [fderiv_const_apply]
    have hexp0 := hcov_frame_expand z hz α a 0
    simp_rw [hpd_col0, zero_add] at hexp0
    have hsum_β0 : ∀ μ : Fin 4,
        (∑ β : Fin 4, christoffel4 g z α μ β * E z β 0) = christoffel4 g z α μ 0 := by
      intro μ; simp_rw [hE_col0 z hz]; simp
    simp_rw [hsum_β0] at hexp0
    rw [hE_pd0 z hz α a, ← hexp0, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [christoffel4_symm hW_open hlor (hU_sub_W hz) α 0 μ]; ring
  have hγ_ode_R : ∀ z ∈ U_box, ∀ c a b : Fin 4,
      pderivE4 0 (fun q => syncRotCoeff4 g E q c a b) z =
        etaMat4 c c * syncFrameCurv4 g E z 0 a c b -
          ∑ d : Fin 4, syncRotCoeff4 g E z d a 0 * syncRotCoeff4 g E z c d b := by
    intro z hz c a b
    have hz_W : z ∈ W_ext := hU_sub_W hz
    let V_b : SpacetimePt4 → Fin 4 → ℝ := fun q δ => E q δ b
    let B_b : SpacetimePt4 → Fin 4 → Fin 4 → ℝ :=
      covDerivCovec4 g (loweredVecField4 g V_b)
    have hVb_cd : ∀ δ : Fin 4, ContDiffOn ℝ 2 (fun q => V_b q δ) U_box :=
      fun δ => (hE_cd δ b).of_le (by simp)
    have hg_cd3_U : ∀ α' β' : Fin 4, ContDiffOn ℝ 3 (fun q => g q α' β') U_box :=
      fun α' β' => ((hg_cd α' β').mono hU_sub_W).of_le (by simp)
    have hlor_U : IsLorentzianMetric4 g U_box :=
      ⟨fun p hp => hlor.symm p (hU_sub_W hp),
       fun p hp => hlor.det_neg p (hU_sub_W hp),
       fun p hp => hlor.exists_timelike p (hU_sub_W hp),
       fun p hp => hlor.spatial_posDef p (hU_sub_W hp)⟩
    have hBb_eq : ∀ q ∈ U_box, ∀ μ σ : Fin 4,
        B_b q μ σ = ∑ α : Fin 4, g q σ α *
          (pderivE4 μ (fun w => E w α b) q + ∑ β : Fin 4, christoffel4 g q α μ β * E q β b) := by
      intro q hq μ σ
      have hg_cd1_U : ∀ α' β' : Fin 4, ContDiffOn ℝ 1 (fun w => g w α' β') U_box :=
        fun α' β' => ((hg_cd α' β').mono hU_sub_W).of_le (by simp)
      have hVb_diff_U : ∀ δ : Fin 4, DifferentiableOn ℝ (fun w => V_b w δ) U_box :=
        fun δ => ((hE_cd δ b).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableOn one_ne_zero
      exact covDerivCovec4_lowered_eq hU_open hg_cd1_U hlor_U hVb_diff_U hq μ σ
    have hBb_0 : ∀ q ∈ U_box, ∀ σ : Fin 4, B_b q 0 σ = 0 := by
      intro q hq σ
      rw [hBb_eq q hq 0 σ]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [hE_pd0 q hq α b]; ring
    have hω_diag : ∀ q : SpacetimePt4, ∀ c' α : Fin 4,
        syncCoframe4 g E q c' α = etaMat4 c' c' * ∑ σ : Fin 4, E q σ c' * g q σ α := by
      intro q c' α
      unfold syncCoframe4
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single c']
      · rw [Matrix.transpose_apply]; ring
      · intro d _ hne
        have h0 : etaMat4 c' d = 0 := by
          dsimp only [etaMat4, minkowskiMetric4]
          exact Matrix.diagonal_apply_ne _ (Ne.symm hne)
        rw [h0]; ring
      · intro h; exact (h (Finset.mem_univ c')).elim
    have hγ_as_B : ∀ q ∈ U_box, ∀ c' a' : Fin 4,
        syncRotCoeff4 g E q c' a' b =
          etaMat4 c' c' * ∑ μ : Fin 4, ∑ σ : Fin 4, E q μ a' * E q σ c' * B_b q μ σ := by
      intro q hq c' a'
      unfold syncRotCoeff4
      simp_rw [hω_diag q c', hBb_eq q hq]
      simp only [Fin.sum_univ_four]; ring
    have hBb_cd : ∀ μ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => B_b q μ σ) U_box := by
      intro μ σ
      have hom_cd : ∀ κ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q => loweredVecField4 g V_b q κ) U_box := fun κ =>
        ContDiffOn.sum fun δ _ => ((hg_cd κ δ).mono hU_sub_W).mul (hE_cd δ b)
      have hdom_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (pderivE4 μ (fun q => loweredVecField4 g V_b q σ)) U_box :=
        contDiffOn_infty.mpr fun m =>
          contDiffOn_pderivE4 hU_open (n := m) ((hom_cd σ).of_le (by simp)) μ
      exact hdom_cd.sub (ContDiffOn.sum fun ρ _ =>
        ((hΓ_cd ρ μ σ).mono hU_sub_W).mul (hom_cd ρ))
    have hE_diff : ∀ μ a' : Fin 4, DifferentiableAt ℝ (fun q => E q μ a') z :=
      fun μ a' => ((hE_cd μ a').contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hBb_diff : ∀ μ σ : Fin 4, DifferentiableAt ℝ (fun q => B_b q μ σ) z :=
      fun μ σ => ((hBb_cd μ σ).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hpd_γ_eq : pderivE4 0 (fun q => syncRotCoeff4 g E q c a b) z =
        etaMat4 c c * ∑ μ : Fin 4, ∑ σ : Fin 4,
          E z μ a * E z σ c * covDeriv2Tensor4 g B_b z 0 μ σ := by
      have hev : (fun q => syncRotCoeff4 g E q c a b) =ᶠ[nhds z]
          fun q => etaMat4 c c * ∑ μ : Fin 4, ∑ σ : Fin 4, E q μ a * E q σ c * B_b q μ σ := by
        filter_upwards [hU_open.mem_nhds hz] with q hq
        exact hγ_as_B q hq c a
      have h1 : pderivE4 0 (fun q => syncRotCoeff4 g E q c a b) z =
          pderivE4 0 (fun q => etaMat4 c c * ∑ μ : Fin 4, ∑ σ : Fin 4,
            E q μ a * E q σ c * B_b q μ σ) z := by
        unfold pderivE4; rw [hev.fderiv_eq]
      rw [h1, pderivE4_const_mul]
      congr 1
      rw [pderivE4_finset_sum Finset.univ fun μ _ =>
        DifferentiableAt.fun_sum fun σ _ => ((hE_diff μ a).fun_mul (hE_diff σ c)).fun_mul (hBb_diff μ σ)]
      have hstep : ∀ μ σ : Fin 4,
          pderivE4 0 (fun q => E q μ a * E q σ c * B_b q μ σ) z =
            pderivE4 0 (fun q => E q μ a) z * E z σ c * B_b z μ σ +
            E z μ a * pderivE4 0 (fun q => E q σ c) z * B_b z μ σ +
            E z μ a * E z σ c * pderivE4 0 (fun q => B_b q μ σ) z := by
        intro μ σ
        rw [pderivE4_mul ((hE_diff μ a).fun_mul (hE_diff σ c)) (hBb_diff μ σ) 0,
            pderivE4_mul (hE_diff μ a) (hE_diff σ c) 0]; ring
      have hsum2 : (∑ μ : Fin 4, pderivE4 0 (fun q => ∑ σ : Fin 4, E q μ a * E q σ c * B_b q μ σ) z) =
          ∑ μ : Fin 4, ∑ σ : Fin 4,
            (pderivE4 0 (fun q => E q μ a) z * E z σ c * B_b z μ σ +
             E z μ a * pderivE4 0 (fun q => E q σ c) z * B_b z μ σ +
             E z μ a * E z σ c * pderivE4 0 (fun q => B_b q μ σ) z) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderivE4_finset_sum Finset.univ fun σ _ =>
          ((hE_diff μ a).fun_mul (hE_diff σ c)).fun_mul (hBb_diff μ σ)]
        exact Finset.sum_congr rfl fun σ _ => hstep μ σ
      rw [hsum2]; unfold covDeriv2Tensor4; simp_rw [hE_pd0 z hz]
      simp only [Fin.sum_univ_four]; ring
    have hcov_B_μ0σ : ∀ μ σ : Fin 4,
        covDeriv2Tensor4 g B_b z μ 0 σ = - ∑ κ : Fin 4, christoffel4 g z κ μ 0 * B_b z κ σ := by
      intro μ σ
      have hpd0 : pderivE4 μ (fun q => B_b q 0 σ) z = 0 := by
        have hev0 : (fun q => B_b q 0 σ) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
          filter_upwards [hU_open.mem_nhds hz] with q hq
          exact hBb_0 q hq σ
        unfold pderivE4; rw [hev0.fderiv_eq]; simp [fderiv_const_apply]
      unfold covDeriv2Tensor4; rw [hpd0]; simp_rw [hBb_0 z hz]
      simp only [Fin.sum_univ_four]; ring
    have hcurl : ∀ μ σ : Fin 4,
        covDeriv2Tensor4 g B_b z 0 μ σ =
          - (∑ κ : Fin 4, christoffel4 g z κ μ 0 * B_b z κ σ) +
          observerCurvProj4 g z (V_b z) 0 μ σ := by
      intro μ σ
      have hc := covCurl_observerDeformation_eq_curvProj4 hU_open hg_cd3_U hlor_U hVb_cd hz 0 μ σ
      change covDeriv2Tensor4 g B_b z 0 μ σ - covDeriv2Tensor4 g B_b z μ 0 σ =
        observerCurvProj4 g z (V_b z) 0 μ σ at hc
      rw [hcov_B_μ0σ μ σ] at hc; linarith
    rw [hpd_γ_eq]; simp_rw [hcurl]
    have hcurv_part :
        (∑ μ : Fin 4, ∑ σ : Fin 4, E z μ a * E z σ c * observerCurvProj4 g z (V_b z) 0 μ σ) =
        syncFrameCurv4 g E z 0 a c b := by
      symm
      unfold syncFrameCurv4 observerCurvProj4
      dsimp only [V_b]
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · have h00 : E z 0 0 = 1 := by rw [hE_col0 z hz 0]; rfl
        rw [h00]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
      · intro τ _ hne
        have hτ0 : E z τ 0 = 0 := by rw [hE_col0 z hz τ]; simp [hne]
        simp [hτ0]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    have hΓ_to_γ : ∀ κ : Fin 4,
        (∑ μ : Fin 4, E z μ a * christoffel4 g z κ μ 0) =
        ∑ d : Fin 4, E z κ d * syncRotCoeff4 g E z d a 0 := by
      intro κ
      have h1 := hE_ode_γ z hz κ a
      rw [hE_pd0 z hz κ a] at h1
      have h2 : (∑ β : Fin 4, christoffel4 g z κ 0 β * E z β a) =
          ∑ μ : Fin 4, E z μ a * christoffel4 g z κ μ 0 := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [christoffel4_symm hW_open hlor hz_W κ 0 μ]; ring
      linarith
    have hconn_part :
        etaMat4 c c * (∑ μ : Fin 4, ∑ σ : Fin 4,
          E z μ a * E z σ c * (- ∑ κ : Fin 4, christoffel4 g z κ μ 0 * B_b z κ σ)) =
        - ∑ d : Fin 4, syncRotCoeff4 g E z d a 0 * syncRotCoeff4 g E z c d b := by
      trans (- (etaMat4 c c * ∑ κ : Fin 4, ∑ σ : Fin 4,
          (∑ μ : Fin 4, E z μ a * christoffel4 g z κ μ 0) * E z σ c * B_b z κ σ))
      · simp only [Fin.sum_univ_four]; ring
      · simp_rw [hΓ_to_γ, hγ_as_B z hz c]
        simp only [Fin.sum_univ_four]; ring
    have hsplit_sum :
        etaMat4 c c * (∑ μ : Fin 4, ∑ σ : Fin 4,
          E z μ a * E z σ c *
            (- (∑ κ : Fin 4, christoffel4 g z κ μ 0 * B_b z κ σ) +
             observerCurvProj4 g z (V_b z) 0 μ σ)) =
        etaMat4 c c * (∑ μ : Fin 4, ∑ σ : Fin 4, E z μ a * E z σ c * observerCurvProj4 g z (V_b z) 0 μ σ) +
        etaMat4 c c * (∑ μ : Fin 4, ∑ σ : Fin 4,
          E z μ a * E z σ c * (- ∑ κ : Fin 4, christoffel4 g z κ μ 0 * B_b z κ σ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_sum, hcurv_part, hconn_part]; ring
  have hR_skew : ∀ z ∈ U_box, ∀ a b c d : Fin 4,
      syncFrameCurv4 g E z a b c d = - syncFrameCurv4 g E z a b d c := by
    intro z _ a b c d; unfold syncFrameCurv4
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [riemannCov4_skew_right g z τ σ α β]; ring
  have hR_dir : ∀ z ∈ U_box, ∀ f a b c d : Fin 4,
      (∑ lam : Fin 4, E z lam f * pderivE4 lam (fun q => syncFrameCurv4 g E q a b c d) z) =
        syncFrameCovCurv4 g E z f a b c d +
          ∑ k : Fin 4,
            (syncRotCoeff4 g E z k f a * syncFrameCurv4 g E z k b c d +
             syncRotCoeff4 g E z k f b * syncFrameCurv4 g E z a k c d +
             syncRotCoeff4 g E z k f c * syncFrameCurv4 g E z a b k d +
             syncRotCoeff4 g E z k f d * syncFrameCurv4 g E z a b c k) := by
    intro z hz f a b c d
    have hE_diff : ∀ μ a' : Fin 4, DifferentiableAt ℝ (fun q => E q μ a') z :=
      fun μ a' => ((hE_cd μ a').contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hRC_diff : ∀ τ σ α β : Fin 4, DifferentiableAt ℝ (fun q => riemannCov4 g q τ σ α β) z :=
      fun τ σ α β => ((hriemCov_cd τ σ α β).contDiffAt (hW_open.mem_nhds (hU_sub_W hz))).differentiableAt (by simp)
    have hpd_term : ∀ lam τ σ α β : Fin 4,
        pderivE4 lam (fun q => E q τ a * E q σ b * E q α c * E q β d * riemannCov4 g q τ σ α β) z =
          pderivE4 lam (fun q => E q τ a) z * E z σ b * E z α c * E z β d * riemannCov4 g z τ σ α β +
          E z τ a * pderivE4 lam (fun q => E q σ b) z * E z α c * E z β d * riemannCov4 g z τ σ α β +
          E z τ a * E z σ b * pderivE4 lam (fun q => E q α c) z * E z β d * riemannCov4 g z τ σ α β +
          E z τ a * E z σ b * E z α c * pderivE4 lam (fun q => E q β d) z * riemannCov4 g z τ σ α β +
          E z τ a * E z σ b * E z α c * E z β d * pderivE4 lam (fun q => riemannCov4 g q τ σ α β) z := by
      intro lam τ σ α β
      have hd12 := (hE_diff τ a).fun_mul (hE_diff σ b)
      have hd123 := hd12.fun_mul (hE_diff α c)
      have hd1234 := hd123.fun_mul (hE_diff β d)
      rw [pderivE4_mul hd1234 (hRC_diff τ σ α β) lam,
          pderivE4_mul hd123 (hE_diff β d) lam,
          pderivE4_mul hd12 (hE_diff α c) lam,
          pderivE4_mul (hE_diff τ a) (hE_diff σ b) lam]; ring
    have hpd_R : ∀ lam : Fin 4,
        pderivE4 lam (fun q => syncFrameCurv4 g E q a b c d) z =
          ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderivE4 lam (fun q => E q τ a * E q σ b * E q α c * E q β d * riemannCov4 g q τ σ α β) z := by
      intro lam; unfold syncFrameCurv4
      have hd4 : ∀ τ σ α β : Fin 4,
          DifferentiableAt ℝ (fun q => E q τ a * E q σ b * E q α c * E q β d * riemannCov4 g q τ σ α β) z :=
        fun τ σ α β => ((((hE_diff τ a).fun_mul (hE_diff σ b)).fun_mul (hE_diff α c)).fun_mul
          (hE_diff β d)).fun_mul (hRC_diff τ σ α β)
      rw [pderivE4_finset_sum Finset.univ (fun τ _ =>
        DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun α _ =>
          DifferentiableAt.fun_sum fun β _ => hd4 τ σ α β) lam]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [pderivE4_finset_sum Finset.univ (fun σ _ =>
        DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ => hd4 τ σ α β) lam]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderivE4_finset_sum Finset.univ (fun α _ =>
        DifferentiableAt.fun_sum fun β _ => hd4 τ σ α β) lam]
      refine Finset.sum_congr rfl fun α _ => ?_
      exact pderivE4_finset_sum Finset.univ (fun β _ => hd4 τ σ α β) lam
    let Γf : Fin 4 → Fin 4 → ℝ := fun ν μ => ∑ lam : Fin 4, E z lam f * christoffel4 g z ν lam μ
    let dT : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun τ σ α β =>
      ∑ lam : Fin 4, E z lam f * pderivE4 lam (fun q => riemannCov4 g q τ σ α β) z
    have hdE_rel : ∀ ν a' : Fin 4,
        (∑ lam : Fin 4, E z lam f * pderivE4 lam (fun q => E q ν a') z) =
          (∑ k : Fin 4, E z ν k * syncRotCoeff4 g E z k f a') -
          ∑ μ : Fin 4, Γf ν μ * E z μ a' := by
      intro ν a'
      have hex := hcov_frame_expand z hz ν f a'
      have hsplit : (∑ lam : Fin 4, E z lam f *
          (pderivE4 lam (fun q => E q ν a') z + ∑ μ : Fin 4, christoffel4 g z ν lam μ * E z μ a')) =
          (∑ lam : Fin 4, E z lam f * pderivE4 lam (fun q => E q ν a') z) +
          ∑ μ : Fin 4, Γf ν μ * E z μ a' := by
        dsimp only [Γf]; simp only [Fin.sum_univ_four]; ring
      linarith
    simp_rw [hpd_R, hpd_term]
    have hpull_lam :
        (∑ lam : Fin 4, E z lam f * ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          (pderivE4 lam (fun q => E q τ a) z * E z σ b * E z α c * E z β d * riemannCov4 g z τ σ α β +
           E z τ a * pderivE4 lam (fun q => E q σ b) z * E z α c * E z β d * riemannCov4 g z τ σ α β +
           E z τ a * E z σ b * pderivE4 lam (fun q => E q α c) z * E z β d * riemannCov4 g z τ σ α β +
           E z τ a * E z σ b * E z α c * pderivE4 lam (fun q => E q β d) z * riemannCov4 g z τ σ α β +
           E z τ a * E z σ b * E z α c * E z β d * pderivE4 lam (fun q => riemannCov4 g q τ σ α β) z)) =
        ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          ((∑ lam : Fin 4, E z lam f * pderivE4 lam (fun q => E q τ a) z) *
              E z σ b * E z α c * E z β d * riemannCov4 g z τ σ α β +
           E z τ a * (∑ lam : Fin 4, E z lam f * pderivE4 lam (fun q => E q σ b) z) *
              E z α c * E z β d * riemannCov4 g z τ σ α β +
           E z τ a * E z σ b * (∑ lam : Fin 4, E z lam f * pderivE4 lam (fun q => E q α c) z) *
              E z β d * riemannCov4 g z τ σ α β +
           E z τ a * E z σ b * E z α c *
              (∑ lam : Fin 4, E z lam f * pderivE4 lam (fun q => E q β d) z) * riemannCov4 g z τ σ α β +
           E z τ a * E z σ b * E z α c * E z β d * dT τ σ α β) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
      dsimp only [dT]; simp only [Fin.sum_univ_four]; ring
    rw [hpull_lam]
    simp_rw [hdE_rel]
    have halg := frame4_directional_algebra (E z) (fun k a' => syncRotCoeff4 g E z k f a') Γf
      (riemannCov4 g z) dT a b c d
    rw [halg]
    congr 1
    unfold syncFrameCovCurv4
    trans (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ lam : Fin 4,
        E z lam f * E z τ a * E z σ b * E z α c * E z β d * covDerivRiemannCov4 g z lam τ σ α β)
    · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      dsimp only [dT, Γf]; unfold covDerivRiemannCov4
      simp only [Fin.sum_univ_four]; ring
    · symm
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  have hDR_bianchi : ∀ z ∈ U_box, ∀ f a b c d : Fin 4,
      syncFrameCovCurv4 g E z f a b c d +
        syncFrameCovCurv4 g E z c a b d f +
        syncFrameCovCurv4 g E z d a b f c = 0 := by
    intro z hz f a b c d
    have hg_cd3 : ∀ α' β' : Fin 4, ContDiffOn ℝ 3 (fun p => g p α' β') W_ext :=
      fun α' β' => (hg_cd α' β').of_le (by simp)
    have hsb : ∀ lam τ σ α β : Fin 4,
        covDerivRiemannCov4 g z lam τ σ α β +
          covDerivRiemannCov4 g z α τ σ β lam +
          covDerivRiemannCov4 g z β τ σ lam α = 0 :=
      fun lam τ σ α β => covDerivRiemannCov4_second_bianchi hW_open hg_cd3 hlor (hU_sub_W hz) lam τ σ α β
    have hpull_ts : ∀ (f' c' d' : Fin 4),
        syncFrameCovCurv4 g E z f' a b c' d' =
        ∑ τ : Fin 4, ∑ σ : Fin 4,
          E z τ a * E z σ b *
            ∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              E z lam f' * E z α c' * E z β d' * covDerivRiemannCov4 g z lam τ σ α β := by
      intro f' c' d'; unfold syncFrameCovCurv4
      trans (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          E z lam f' * E z τ a * E z σ b * E z α c' * E z β d' *
            covDerivRiemannCov4 g z lam τ σ α β)
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => by ring
    rw [hpull_ts f c d, hpull_ts c d f, hpull_ts d f c]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun σ _ => ?_
    have h3 :
        (∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          E z lam f * E z α c * E z β d * covDerivRiemannCov4 g z lam τ σ α β) +
        (∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          E z lam c * E z α d * E z β f * covDerivRiemannCov4 g z lam τ σ α β) +
        (∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          E z lam d * E z α f * E z β c * covDerivRiemannCov4 g z lam τ σ α β) =
        ∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          E z lam f * E z α c * E z β d *
            (covDerivRiemannCov4 g z lam τ σ α β +
             covDerivRiemannCov4 g z α τ σ β lam +
             covDerivRiemannCov4 g z β τ σ lam α) := by
      simp only [Fin.sum_univ_four]; ring
    rw [← mul_add, ← mul_add, h3]
    simp_rw [hsb, mul_zero, Finset.sum_const_zero]
    ring
  have hDR_div : ∀ z ∈ U_box, ∀ a b d : Fin 4,
      ∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * syncFrameCovCurv4 g E z f a b c d = 0 := by
    intro z hz a b d
    have hg_cd3 : ∀ α' β' : Fin 4, ContDiffOn ℝ 3 (fun p => g p α' β') W_ext :=
      fun α' β' => (hg_cd α' β').of_le (by simp)
    have hginv_entry : ∀ lam α : Fin 4,
        (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * E z lam f * E z α c) = (g z)⁻¹ lam α := by
      intro lam α; rw [hginv_E z hz]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    have hvdiv : ∀ τ σ β : Fin 4,
        ∑ lam : Fin 4, ∑ α : Fin 4, (g z)⁻¹ lam α * covDerivRiemannCov4 g z lam τ σ α β = 0 :=
      fun τ σ β => covDerivRiemannCov4_vacuum_div_zero hW_open hg_cd3 hg_vac (hU_sub_W hz) τ σ β
    have hpull_tsb : ∀ (f c : Fin 4),
        etaMat4 f c * syncFrameCovCurv4 g E z f a b c d =
        ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4,
          E z τ a * E z σ b * E z β d *
            ∑ lam : Fin 4, ∑ α : Fin 4,
              (etaMat4 f c * E z lam f * E z α c) * covDerivRiemannCov4 g z lam τ σ α β := by
      intro f c; unfold syncFrameCovCurv4
      trans (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          etaMat4 f c * (E z lam f * E z τ a * E z σ b * E z α c * E z β d *
            covDerivRiemannCov4 g z lam τ σ α β))
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
        trans (∑ β : Fin 4, ∑ lam : Fin 4, ∑ α : Fin 4,
            etaMat4 f c * (E z lam f * E z τ a * E z σ b * E z α c * E z β d *
              covDerivRiemannCov4 g z lam τ σ α β))
        · trans (∑ lam : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4,
              etaMat4 f c * (E z lam f * E z τ a * E z σ b * E z α c * E z β d *
                covDerivRiemannCov4 g z lam τ σ α β))
          · exact Finset.sum_congr rfl fun lam _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun β _ => ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hpull_tsb]
    let F_term : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun f c τ σ β =>
      E z τ a * E z σ b * E z β d *
        ∑ lam : Fin 4, ∑ α : Fin 4,
          (etaMat4 f c * E z lam f * E z α c) * covDerivRiemannCov4 g z lam τ σ α β
    change (∑ f : Fin 4, ∑ c : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, F_term f c τ σ β) = 0
    have hsw1 : ∀ f : Fin 4,
        (∑ c : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, F_term f c τ σ β) =
        ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, ∑ c : Fin 4, F_term f c τ σ β := by
      intro f; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun τ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun β _ => ?_
    dsimp only [F_term]; simp_rw [← Finset.mul_sum]
    have hin :
        (∑ f : Fin 4, ∑ c : Fin 4, ∑ lam : Fin 4, ∑ α : Fin 4,
          (etaMat4 f c * E z lam f * E z α c) * covDerivRiemannCov4 g z lam τ σ α β) =
        ∑ lam : Fin 4, ∑ α : Fin 4,
          (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * E z lam f * E z α c) *
            covDerivRiemannCov4 g z lam τ σ α β := by
      simp only [Fin.sum_univ_four]; ring
    rw [hin]; simp_rw [hginv_entry, hvdiv, mul_zero]
  exact ⟨hγ_cd, hR_cd, hginv_E, hE_ode_γ, hγ_ode_R, hR_skew, hR_dir, hDR_bianchi, hDR_div⟩


private def syncUnitE0 : Fin 4 → ℝ :=
  fun μ => if μ = 0 then 1 else 0

private def syncMaxwellFlatCurrent4 (F : SpacetimePt4 → Fin 4 → Fin 4 → ℝ)
    (q : SpacetimePt4) : Fin 4 → ℝ :=
  maxwellObserverCurrent4 minkowskiMetric4 0 syncUnitE0 (F q)

private def syncMaxwellPairCurrent4
    (E₁ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (F : SpacetimePt4 → Fin 4 → Fin 4 → ℝ)
    (q : SpacetimePt4) (μ : Fin 4) : ℝ :=
  ∑ f : Fin 4, E₁ q μ f * syncMaxwellFlatCurrent4 F q f

/-- Pointwise divergence identity for the `E₁`-pushed-forward Minkowski Maxwell observer current
`J(q)^μ = ∑_f E₁(q)^μ_f j_F(q)^f` of any skew-symmetric frame `2`-form field `F(q)_{c d}`. -/
private lemma maxwell_frame_pushforward_div
    {U_box : Set SpacetimePt4} (hU_open : IsOpen U_box)
    {E₁ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    {F : SpacetimePt4 → Fin 4 → Fin 4 → ℝ}
    {z : SpacetimePt4} (hz : z ∈ U_box)
    (hE₁_diff : ∀ μ f : Fin 4, DifferentiableAt ℝ (fun q => E₁ q μ f) z)
    (hF_diff : ∀ c d : Fin 4, DifferentiableAt ℝ (fun q => F q c d) z)
    (hF_skew : ∀ q ∈ U_box, ∀ c d : Fin 4, F q c d = - F q d c) :
    let DF : Fin 4 → Fin 4 → Fin 4 → ℝ := fun f c d =>
      ∑ μ : Fin 4, E₁ z μ f * pderivE4 μ (fun q => F q c d) z
    (∀ μ : Fin 4, DifferentiableAt ℝ (fun q => syncMaxwellPairCurrent4 E₁ F q μ) z) ∧
    (∑ μ : Fin 4, pderivE4 μ (fun q => syncMaxwellPairCurrent4 E₁ F q μ) z) =
      (∑ f : Fin 4, (∑ μ : Fin 4, pderivE4 μ (fun q => E₁ q μ f) z) *
        syncMaxwellFlatCurrent4 F z f) +
      (- (∑ d : Fin 4, ∑ σ : Fin 4,
            etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF f c d) * F z 0 σ) +
       (1 / 2 : ℝ) *
          (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            etaMat4 c κ * etaMat4 d σ * F z c d *
              (DF 0 κ σ + DF κ σ 0 + DF σ 0 κ))) := by
  intro DF
  obtain ⟨_, hmink_inv, _⟩ := isLorentzianMetric4_minkowskiMetric4_univ
  have hj_stress_eq : ∀ q : SpacetimePt4, ∀ f : Fin 4,
      syncMaxwellFlatCurrent4 F q f =
        (-1 : ℝ) * ((1 / 2 : ℝ) *
            (∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
              (etaMat4 f c * etaMat4 d σ) *
                (F q c d * F q 0 σ + F q c d * F q 0 σ)) -
           ((1 / 4 : ℝ) * (if f = 0 then 1 else 0)) *
            (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (etaMat4 c κ * etaMat4 d σ) * (F q c d * F q κ σ))) := by
    intro q f
    unfold syncMaxwellFlatCurrent4 maxwellObserverCurrent4
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp only [syncUnitE0, ↓reduceIte, one_mul]
      unfold maxwellStress4
      rw [hmink_inv]
      have hB :
          (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            etaMat4 c κ * etaMat4 d σ * F q c d * F q κ σ) =
          ∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (etaMat4 c κ * etaMat4 d σ) * (F q c d * F q κ σ) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [hB]; ring
    · intro ρ _ hne; simp [syncUnitE0, hne]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hj_diff : ∀ f : Fin 4, DifferentiableAt ℝ (fun q => syncMaxwellFlatCurrent4 F q f) z := by
    intro f
    have hfn : (fun q => syncMaxwellFlatCurrent4 F q f) = fun q =>
        (-1 : ℝ) * ((1 / 2 : ℝ) *
            (∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
              (etaMat4 f c * etaMat4 d σ) *
                (F q c d * F q 0 σ + F q c d * F q 0 σ)) -
           ((1 / 4 : ℝ) * (if f = 0 then 1 else 0)) *
            (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (etaMat4 c κ * etaMat4 d σ) * (F q c d * F q κ σ))) := by
      funext q; exact hj_stress_eq q f
    rw [hfn]
    refine (DifferentiableAt.sub ?_ ?_).const_mul (-1 : ℝ)
    · refine (DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
        DifferentiableAt.fun_sum fun σ _ => ?_).const_mul _
      exact (((hF_diff c d).fun_mul (hF_diff 0 σ)).fun_add
        ((hF_diff c d).fun_mul (hF_diff 0 σ))).const_mul _
    · refine (DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
        DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun σ _ => ?_).const_mul _
      exact ((hF_diff c d).fun_mul (hF_diff κ σ)).const_mul _
  have hJ_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => syncMaxwellPairCurrent4 E₁ F q μ) z :=
    fun μ => DifferentiableAt.fun_sum fun f _ => (hE₁_diff μ f).fun_mul (hj_diff f)
  refine ⟨hJ_diff, ?_⟩
  have hsplit_J :
      (∑ μ : Fin 4, pderivE4 μ (fun q => syncMaxwellPairCurrent4 E₁ F q μ) z) =
      (∑ f : Fin 4, (∑ μ : Fin 4, pderivE4 μ (fun q => E₁ q μ f) z) *
        syncMaxwellFlatCurrent4 F z f) +
      (∑ f : Fin 4, ∑ μ : Fin 4, E₁ z μ f *
        pderivE4 μ (fun q => syncMaxwellFlatCurrent4 F q f) z) := by
    have hμ : ∀ μ : Fin 4,
        pderivE4 μ (fun q => syncMaxwellPairCurrent4 E₁ F q μ) z =
          ∑ f : Fin 4, (pderivE4 μ (fun q => E₁ q μ f) z * syncMaxwellFlatCurrent4 F z f +
                       E₁ z μ f * pderivE4 μ (fun q => syncMaxwellFlatCurrent4 F q f) z) := by
      intro μ
      unfold syncMaxwellPairCurrent4
      rw [pderivE4_finset_sum Finset.univ (fun f _ => (hE₁_diff μ f).fun_mul (hj_diff f)) μ]
      exact Finset.sum_congr rfl fun f _ => pderivE4_mul (hE₁_diff μ f) (hj_diff f) μ
    simp_rw [hμ]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hDF_skew : ∀ f c d : Fin 4, DF f c d = - DF f d c := by
    intro f c d
    dsimp only [DF]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hev_sk : (fun q => F q c d) =ᶠ[nhds z] fun q => (-1 : ℝ) * F q d c := by
      filter_upwards [hU_open.mem_nhds hz] with q hq
      rw [hF_skew q hq c d]; ring
    have hpd_sk : pderivE4 μ (fun q => F q c d) z = - pderivE4 μ (fun q => F q d c) z := by
      have h1 : pderivE4 μ (fun q => F q c d) z =
          pderivE4 μ (fun q => (-1 : ℝ) * F q d c) z := by
        unfold pderivE4; rw [hev_sk.fderiv_eq]
      rw [h1, pderivE4_const_mul]; ring
    rw [hpd_sk]; ring
  have hD1_j : ∀ f : Fin 4,
      (∑ μ : Fin 4, E₁ z μ f * pderivE4 μ (fun q => syncMaxwellFlatCurrent4 F q f) z) =
      - ((1 / 2 : ℝ) *
          (∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
            etaMat4 f c * etaMat4 d σ *
              (DF f c d * F z 0 σ + F z c d * DF f 0 σ +
               DF f c d * F z 0 σ + F z c d * DF f 0 σ)) -
         (1 / 4 : ℝ) * (if f = 0 then 1 else 0) *
          (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            etaMat4 c κ * etaMat4 d σ *
              (DF f c d * F z κ σ + F z c d * DF f κ σ))) := by
    intro f
    have hpd_j : ∀ μ : Fin 4,
        pderivE4 μ (fun q => syncMaxwellFlatCurrent4 F q f) z =
        - ((1 / 2 : ℝ) *
            (∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
              etaMat4 f c * etaMat4 d σ *
                (pderivE4 μ (fun q => F q c d) z * F z 0 σ +
                 F z c d * pderivE4 μ (fun q => F q 0 σ) z +
                 pderivE4 μ (fun q => F q c d) z * F z 0 σ +
                 F z c d * pderivE4 μ (fun q => F q 0 σ) z)) -
           ((1 / 4 : ℝ) * (if f = 0 then 1 else 0)) *
            (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              etaMat4 c κ * etaMat4 d σ *
                (pderivE4 μ (fun q => F q c d) z * F z κ σ +
                 F z c d * pderivE4 μ (fun q => F q κ σ) z))) := by
      intro μ
      have hfn : (fun q => syncMaxwellFlatCurrent4 F q f) = fun q =>
          (-1 : ℝ) * ((1 / 2 : ℝ) *
            (∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
              (etaMat4 f c * etaMat4 d σ) *
                (F q c d * F q 0 σ + F q c d * F q 0 σ)) -
           ((1 / 4 : ℝ) * (if f = 0 then 1 else 0)) *
            (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (etaMat4 c κ * etaMat4 d σ) * (F q c d * F q κ σ))) := by
        funext q; exact hj_stress_eq q f
      rw [hfn, pderivE4_const_mul]
      have hd_A : DifferentiableAt ℝ (fun q =>
          ∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
            (etaMat4 f c * etaMat4 d σ) *
              (F q c d * F q 0 σ + F q c d * F q 0 σ)) z :=
        DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun σ _ =>
            (((hF_diff c d).fun_mul (hF_diff 0 σ)).fun_add
             ((hF_diff c d).fun_mul (hF_diff 0 σ))).const_mul _
      have hd_B : DifferentiableAt ℝ (fun q =>
          ∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (etaMat4 c κ * etaMat4 d σ) * (F q c d * F q κ σ)) z :=
        DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun σ _ =>
            ((hF_diff c d).fun_mul (hF_diff κ σ)).const_mul _
      rw [pderivE4_sub (hd_A.const_mul _) (hd_B.const_mul _) μ,
          pderivE4_const_mul, pderivE4_const_mul]
      have hA_eval :
          pderivE4 μ (fun q => ∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
            (etaMat4 f c * etaMat4 d σ) *
              (F q c d * F q 0 σ + F q c d * F q 0 σ)) z =
          ∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
            etaMat4 f c * etaMat4 d σ *
              (pderivE4 μ (fun q => F q c d) z * F z 0 σ +
               F z c d * pderivE4 μ (fun q => F q 0 σ) z +
               pderivE4 μ (fun q => F q c d) z * F z 0 σ +
               F z c d * pderivE4 μ (fun q => F q 0 σ) z) := by
        rw [pderivE4_finset_sum Finset.univ (fun c _ =>
          DifferentiableAt.fun_sum fun d _ => DifferentiableAt.fun_sum fun σ _ =>
            (((hF_diff c d).fun_mul (hF_diff 0 σ)).fun_add
             ((hF_diff c d).fun_mul (hF_diff 0 σ))).const_mul _) μ]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [pderivE4_finset_sum Finset.univ (fun d _ =>
          DifferentiableAt.fun_sum fun σ _ =>
            (((hF_diff c d).fun_mul (hF_diff 0 σ)).fun_add
             ((hF_diff c d).fun_mul (hF_diff 0 σ))).const_mul _) μ]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [pderivE4_finset_sum Finset.univ (fun σ _ =>
          (((hF_diff c d).fun_mul (hF_diff 0 σ)).fun_add
           ((hF_diff c d).fun_mul (hF_diff 0 σ))).const_mul _) μ]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [pderivE4_const_mul,
            pderivE4_add ((hF_diff c d).fun_mul (hF_diff 0 σ))
              ((hF_diff c d).fun_mul (hF_diff 0 σ)) μ,
            pderivE4_mul (hF_diff c d) (hF_diff 0 σ) μ]
        ring
      have hB_eval :
          pderivE4 μ (fun q => ∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (etaMat4 c κ * etaMat4 d σ) * (F q c d * F q κ σ)) z =
          ∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            etaMat4 c κ * etaMat4 d σ *
              (pderivE4 μ (fun q => F q c d) z * F z κ σ +
               F z c d * pderivE4 μ (fun q => F q κ σ) z) := by
        rw [pderivE4_finset_sum Finset.univ (fun c _ =>
          DifferentiableAt.fun_sum fun d _ => DifferentiableAt.fun_sum fun κ _ =>
            DifferentiableAt.fun_sum fun σ _ =>
              ((hF_diff c d).fun_mul (hF_diff κ σ)).const_mul _) μ]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [pderivE4_finset_sum Finset.univ (fun d _ =>
          DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun σ _ =>
            ((hF_diff c d).fun_mul (hF_diff κ σ)).const_mul _) μ]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [pderivE4_finset_sum Finset.univ (fun κ _ =>
          DifferentiableAt.fun_sum fun σ _ =>
            ((hF_diff c d).fun_mul (hF_diff κ σ)).const_mul _) μ]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [pderivE4_finset_sum Finset.univ (fun σ _ =>
          ((hF_diff c d).fun_mul (hF_diff κ σ)).const_mul _) μ]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [pderivE4_const_mul, pderivE4_mul (hF_diff c d) (hF_diff κ σ) μ]
      rw [hA_eval, hB_eval]; ring
    simp_rw [hpd_j]
    have hpush_A :
        (∑ μ : Fin 4, E₁ z μ f * ∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
          etaMat4 f c * etaMat4 d σ *
            (pderivE4 μ (fun q => F q c d) z * F z 0 σ +
             F z c d * pderivE4 μ (fun q => F q 0 σ) z +
             pderivE4 μ (fun q => F q c d) z * F z 0 σ +
             F z c d * pderivE4 μ (fun q => F q 0 σ) z)) =
        ∑ c : Fin 4, ∑ d : Fin 4, ∑ σ : Fin 4,
          etaMat4 f c * etaMat4 d σ *
            (DF f c d * F z 0 σ + F z c d * DF f 0 σ +
             DF f c d * F z 0 σ + F z c d * DF f 0 σ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [DF]; simp only [Fin.sum_univ_four]; ring
    have hpush_B :
        (∑ μ : Fin 4, E₁ z μ f * ∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          etaMat4 c κ * etaMat4 d σ *
            (pderivE4 μ (fun q => F q c d) z * F z κ σ +
             F z c d * pderivE4 μ (fun q => F q κ σ) z)) =
        ∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          etaMat4 c κ * etaMat4 d σ *
            (DF f c d * F z κ σ + F z c d * DF f κ σ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [DF]; simp only [Fin.sum_univ_four]; ring
    have hlin : ∀ (A B : Fin 4 → ℝ) (c₁ c₂ : ℝ),
        (∑ μ : Fin 4, E₁ z μ f * (- (c₁ * A μ - c₂ * B μ))) =
        - (c₁ * (∑ μ : Fin 4, E₁ z μ f * A μ) - c₂ * (∑ μ : Fin 4, E₁ z μ f * B μ)) := by
      intro A B c₁ c₂
      simp only [Fin.sum_univ_four]; ring
    rw [hlin, hpush_A, hpush_B, mul_assoc]
  have hη_sym : ∀ c d : Fin 4, etaMat4 c d = etaMat4 d c :=
    fun c d => congrFun (congrFun (Matrix.isSymm_diagonal _ : etaMat4.IsSymm).eq d) c
  have hdiv_id := maxwellStress4_inhomogeneous_principal_div
    hη_sym (hF_skew z hz) (hF_skew z hz) hDF_skew hDF_skew 0
  have hsecond_eq :
      (∑ f : Fin 4, ∑ μ : Fin 4, E₁ z μ f *
        pderivE4 μ (fun q => syncMaxwellFlatCurrent4 F q f) z) =
      - (∑ d : Fin 4, ∑ σ : Fin 4,
          etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF f c d) * F z 0 σ) +
      (1 / 2 : ℝ) *
        (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          etaMat4 c κ * etaMat4 d σ * F z c d *
            (DF 0 κ σ + DF κ σ 0 + DF σ 0 κ)) := by
    simp_rw [hD1_j, Finset.sum_neg_distrib]
    rw [hdiv_id]
    have h1 : (1 / 2 : ℝ) *
        (∑ d : Fin 4, ∑ σ : Fin 4,
          etaMat4 d σ * ((∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF f c d) * F z 0 σ +
                         (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF f c d) * F z 0 σ)) =
        ∑ d : Fin 4, ∑ σ : Fin 4,
          etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF f c d) * F z 0 σ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
    have h2 : (1 / 4 : ℝ) *
        (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          etaMat4 c κ * etaMat4 d σ *
            (F z c d * (DF 0 κ σ + DF κ σ 0 + DF σ 0 κ) +
             F z c d * (DF 0 κ σ + DF κ σ 0 + DF σ 0 κ))) =
        (1 / 2 : ℝ) *
        (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          etaMat4 c κ * etaMat4 d σ * F z c d *
            (DF 0 κ σ + DF κ σ 0 + DF σ 0 κ)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
    linarith
  rw [hsplit_J, hsecond_eq]


private def syncFrameDiff4 (E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) (α a : Fin 4) : ℝ :=
  E₁ z α a - E₂ z α a

private def syncRotDiff4 (g₁ g₂ : Sym2Field4)
    (E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) (c a b : Fin 4) : ℝ :=
  syncRotCoeff4 g₁ E₁ z c a b - syncRotCoeff4 g₂ E₂ z c a b

private def syncCurvDiff4 (g₁ g₂ : Sym2Field4)
    (E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) (a b c d : Fin 4) : ℝ :=
  syncFrameCurv4 g₁ E₁ z a b c d - syncFrameCurv4 g₂ E₂ z a b c d

private def syncNormSqE4 (E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) : ℝ :=
  ∑ α : Fin 4, ∑ a : Fin 4, (syncFrameDiff4 E₁ E₂ z α a) ^ 2

private def syncNormSqRot4 (g₁ g₂ : Sym2Field4)
    (E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) : ℝ :=
  ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b) ^ 2

private def syncNormSqCurv4 (g₁ g₂ : Sym2Field4)
    (E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2

private def syncDiffOdeCurrent4 (g₁ g₂ : Sym2Field4)
    (E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) (μ : Fin 4) : ℝ :=
  (syncNormSqE4 E₁ E₂ z + syncNormSqRot4 g₁ g₂ E₁ E₂ z) * syncUnitE0 μ

private def syncDiffTotalCurrent4 (g₁ g₂ : Sym2Field4)
    (E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (z : SpacetimePt4) (μ : Fin 4) : ℝ :=
  syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ z μ +
  2 * ∑ a : Fin 4, ∑ b : Fin 4,
    syncMaxwellPairCurrent4 E₁ (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z μ

private lemma minkowski_future_causal_abs_le_zero {v : Fin 4 → ℝ}
    (hv : IsFutureCausalRel4 minkowskiMetric4 0 syncUnitE0 v) (f : Fin 4) :
    |v f| ≤ v 0 := by
  have h1 := hv.1
  simp only [minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    Fin.sum_univ_four] at h1
  have h2 := hv.2
  simp only [syncUnitE0, minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    Fin.sum_univ_four] at h2
  have hv0 : 0 ≤ v 0 := by norm_num at h2; linarith
  have hq : -(v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 ≤ 0 := by norm_num at h1; linarith
  rw [← sq_le_sq₀ (abs_nonneg _) hv0, sq_abs]
  fin_cases f <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact le_rfl
  · linarith only [hq, sq_nonneg (v 2), sq_nonneg (v 3)]
  · linarith only [hq, sq_nonneg (v 1), sq_nonneg (v 3)]
  · linarith only [hq, sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Pointwise divergence bound for each `(a, b)` pushed-forward Maxwell curvature-difference
current `syncMaxwellPairCurrent4`, cancelling `DR₁ - DR₂` via the vacuum divergence and second
Bianchi identities. -/
private lemma sync_maxwell_pair_div_bound
    {U_box : Set SpacetimePt4} (hU_open : IsOpen U_box)
    {g₁ g₂ : Sym2Field4}
    {E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    {z : SpacetimePt4} (hz : z ∈ U_box)
    {M_bg J0 : ℝ} (hM_bg_pos : 0 < M_bg) (hJ0_nn : 0 ≤ J0)
    (hR₁_cd : ∀ a b c d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => syncFrameCurv4 g₁ E₁ q a b c d) U_box)
    (hR₂_cd : ∀ a b c d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => syncFrameCurv4 g₂ E₂ q a b c d) U_box)
    (hE₁_cd : ∀ μ f : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => E₁ q μ f) U_box)
    (hΔR_skew : ∀ q ∈ U_box, ∀ a b c d : Fin 4,
      syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d = - syncCurvDiff4 g₁ g₂ E₁ E₂ q a b d c)
    (hR₁_dir : ∀ f a b c d : Fin 4,
      (∑ lam : Fin 4, E₁ z lam f * pderivE4 lam (fun q => syncFrameCurv4 g₁ E₁ q a b c d) z) =
        syncFrameCovCurv4 g₁ E₁ z f a b c d +
        ∑ k : Fin 4,
          (syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d +
           syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d +
           syncRotCoeff4 g₁ E₁ z k f c * syncFrameCurv4 g₁ E₁ z a b k d +
           syncRotCoeff4 g₁ E₁ z k f d * syncFrameCurv4 g₁ E₁ z a b c k))
    (hR₂_dir : ∀ f a b c d : Fin 4,
      (∑ lam : Fin 4, E₂ z lam f * pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z) =
        syncFrameCovCurv4 g₂ E₂ z f a b c d +
        ∑ k : Fin 4,
          (syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d +
           syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d +
           syncRotCoeff4 g₂ E₂ z k f c * syncFrameCurv4 g₂ E₂ z a b k d +
           syncRotCoeff4 g₂ E₂ z k f d * syncFrameCurv4 g₂ E₂ z a b c k))
    (hDR₁_bianchi : ∀ f a b c d : Fin 4,
      syncFrameCovCurv4 g₁ E₁ z f a b c d +
      syncFrameCovCurv4 g₁ E₁ z c a b d f +
      syncFrameCovCurv4 g₁ E₁ z d a b f c = 0)
    (hDR₂_bianchi : ∀ f a b c d : Fin 4,
      syncFrameCovCurv4 g₂ E₂ z f a b c d +
      syncFrameCovCurv4 g₂ E₂ z c a b d f +
      syncFrameCovCurv4 g₂ E₂ z d a b f c = 0)
    (hDR₁_div : ∀ a b d : Fin 4,
      (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * syncFrameCovCurv4 g₁ E₁ z f a b c d) = 0)
    (hDR₂_div : ∀ a b d : Fin 4,
      (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * syncFrameCovCurv4 g₂ E₂ z f a b c d) = 0)
    (hj_causal : ∀ a b : Fin 4,
      IsFutureCausalRel4 minkowskiMetric4 0 syncUnitE0
        (syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z))
    (hj_zero_le : ∀ a b : Fin 4,
      syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z 0 ≤ J0)
    (hdivE₁_bd : ∀ f : Fin 4, |∑ μ : Fin 4, pderivE4 μ (fun q => E₁ q μ f) z| ≤ M_bg)
    (hγ_bd : ∀ c a b : Fin 4,
      |syncRotCoeff4 g₁ E₁ z c a b| ≤ M_bg ∧ |syncRotCoeff4 g₂ E₂ z c a b| ≤ M_bg)
    (hR₁_bd : ∀ a b c d : Fin 4, |syncFrameCurv4 g₁ E₁ z a b c d| ≤ M_bg)
    (hdR₂_bd : ∀ lam a b c d : Fin 4,
      |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z| ≤ M_bg)
    (hcomp_E : ∀ α a : Fin 4, (syncFrameDiff4 E₁ E₂ z α a) ^ 2 ≤ 2 * J0)
    (hcomp_γ : ∀ c a b : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b) ^ 2 ≤ 2 * J0)
    (hcomp_R : ∀ a b c d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2 ≤ 2 * J0)
    (a b : Fin 4) :
    (∀ μ : Fin 4, DifferentiableAt ℝ
      (fun q => syncMaxwellPairCurrent4 E₁
        (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z) ∧
    |∑ μ : Fin 4, pderivE4 μ
      (fun q => syncMaxwellPairCurrent4 E₁
        (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z| ≤
    100000 * M_bg * J0 := by
  have hprod_le : ∀ {X Y : ℝ}, X ^ 2 ≤ 2 * J0 → Y ^ 2 ≤ 2 * J0 → |X * Y| ≤ 2 * J0 := by
    intro X Y hX hY
    rw [abs_mul]
    nlinarith [sq_nonneg (|X| - |Y|), sq_abs X, sq_abs Y]
  have hE₁_diff : ∀ μ f : Fin 4, DifferentiableAt ℝ (fun q => E₁ q μ f) z :=
    fun μ f => ((hE₁_cd μ f).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
  have hΔR_diff : ∀ c d : Fin 4,
      DifferentiableAt ℝ (fun q => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z :=
    fun c d => (((hR₁_cd a b c d).sub (hR₂_cd a b c d)).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨hJab_d, hJab_eq⟩ := maxwell_frame_pushforward_div hU_open hz hE₁_diff
    hΔR_diff (fun q hq c d => hΔR_skew q hq a b c d)
  refine ⟨hJab_d, ?_⟩
  rw [hJab_eq]
  let F_z : Fin 4 → Fin 4 → ℝ := fun c d => syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d
  let DF_z : Fin 4 → Fin 4 → Fin 4 → ℝ := fun f c d =>
    ∑ μ : Fin 4, E₁ z μ f * pderivE4 μ (fun q => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z
  have hj_comp_le : ∀ f : Fin 4,
      |syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z f| ≤ J0 :=
    fun f => le_trans (minkowski_future_causal_abs_le_zero (hj_causal a b) f) (hj_zero_le a b)
  have hfirst_bd :
      |∑ f : Fin 4, (∑ μ : Fin 4, pderivE4 μ (fun q => E₁ q μ f) z) *
        syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z f| ≤
      4 * M_bg * J0 := by
    calc |∑ f : Fin 4, (∑ μ : Fin 4, pderivE4 μ (fun q => E₁ q μ f) z) *
            syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z f|
        ≤ ∑ f : Fin 4, |(∑ μ : Fin 4, pderivE4 μ (fun q => E₁ q μ f) z) *
            syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z f| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f : Fin 4, (M_bg * J0) := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hdivE₁_bd f) (hj_comp_le f) (abs_nonneg _) hM_bg_pos.le
      _ = 4 * M_bg * J0 := by simp; ring
  let Err : Fin 4 → Fin 4 → Fin 4 → ℝ := fun f c d =>
    (∑ k : Fin 4,
      ((syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d -
        syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d) +
       (syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d -
        syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d) +
       (syncRotCoeff4 g₁ E₁ z k f c * syncFrameCurv4 g₁ E₁ z a b k d -
        syncRotCoeff4 g₂ E₂ z k f c * syncFrameCurv4 g₂ E₂ z a b k d) +
       (syncRotCoeff4 g₁ E₁ z k f d * syncFrameCurv4 g₁ E₁ z a b c k -
        syncRotCoeff4 g₂ E₂ z k f d * syncFrameCurv4 g₂ E₂ z a b c k))) -
    ∑ μ : Fin 4, syncFrameDiff4 E₁ E₂ z μ f *
      pderivE4 μ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z
  have hDF_decomp : ∀ f c d : Fin 4,
      DF_z f c d =
        (syncFrameCovCurv4 g₁ E₁ z f a b c d - syncFrameCovCurv4 g₂ E₂ z f a b c d) +
        Err f c d := by
    intro f c d
    have hR1_diff : DifferentiableAt ℝ (fun q => syncFrameCurv4 g₁ E₁ q a b c d) z :=
      ((hR₁_cd a b c d).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hR2_diff : DifferentiableAt ℝ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z :=
      ((hR₂_cd a b c d).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hpd_sub : ∀ μ : Fin 4,
        pderivE4 μ (fun q => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z =
          pderivE4 μ (fun q => syncFrameCurv4 g₁ E₁ q a b c d) z -
          pderivE4 μ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z :=
      fun μ => pderivE4_sub hR1_diff hR2_diff μ
    have hsplit_E :
        DF_z f c d =
          (∑ μ : Fin 4, E₁ z μ f * pderivE4 μ (fun q => syncFrameCurv4 g₁ E₁ q a b c d) z) -
          (∑ μ : Fin 4, E₂ z μ f * pderivE4 μ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z) -
          (∑ μ : Fin 4, syncFrameDiff4 E₁ E₂ z μ f *
            pderivE4 μ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z) := by
      dsimp only [DF_z]
      unfold syncFrameDiff4
      simp_rw [hpd_sub]
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_E, hR₁_dir f a b c d, hR₂_dir f a b c d]
    dsimp only [Err]
    simp only [Fin.sum_univ_four]; ring
  have hErr_prod_bd : ∀ f c d c' d' : Fin 4,
      |Err f c d * F_z c' d'| ≤ 72 * M_bg * J0 := by
    intro f c d c' d'
    have hF_sq : (F_z c' d') ^ 2 ≤ 2 * J0 := hcomp_R a b c' d'
    have hbilin_diff : ∀ {g1 g2 r1 r2 : ℝ},
        |g1| ≤ M_bg → |g2| ≤ M_bg → |r1| ≤ M_bg →
        (g1 - g2) ^ 2 ≤ 2 * J0 → (r1 - r2) ^ 2 ≤ 2 * J0 →
        |(g1 * r1 - g2 * r2) * F_z c' d'| ≤ 4 * M_bg * J0 := by
      intro g1 g2 r1 r2 _ hg2 hr1 hdg hdr
      have hid : (g1 * r1 - g2 * r2) * F_z c' d' =
          r1 * ((g1 - g2) * F_z c' d') + g2 * ((r1 - r2) * F_z c' d') := by ring
      rw [hid]
      have hp1 := hprod_le hdg hF_sq
      have hp2 := hprod_le hdr hF_sq
      have ht := abs_add_le (r1 * ((g1 - g2) * F_z c' d')) (g2 * ((r1 - r2) * F_z c' d'))
      have ht1 : |r1 * ((g1 - g2) * F_z c' d')| = |r1| * |(g1 - g2) * F_z c' d'| := abs_mul _ _
      have ht2 : |g2 * ((r1 - r2) * F_z c' d')| = |g2| * |(r1 - r2) * F_z c' d'| := abs_mul _ _
      have hm1 : |r1| * |(g1 - g2) * F_z c' d'| ≤ M_bg * (2 * J0) :=
        mul_le_mul hr1 hp1 (abs_nonneg _) hM_bg_pos.le
      have hm2 : |g2| * |(r1 - r2) * F_z c' d'| ≤ M_bg * (2 * J0) :=
        mul_le_mul hg2 hp2 (abs_nonneg _) hM_bg_pos.le
      linarith only [ht, ht1, ht2, hm1, hm2]
    dsimp only [Err]
    rw [sub_mul]
    refine le_trans (abs_sub _ _) ?_
    have hk_bd :
        |(∑ k : Fin 4,
          ((syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d -
            syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d) +
           (syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d -
            syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d) +
           (syncRotCoeff4 g₁ E₁ z k f c * syncFrameCurv4 g₁ E₁ z a b k d -
            syncRotCoeff4 g₂ E₂ z k f c * syncFrameCurv4 g₂ E₂ z a b k d) +
           (syncRotCoeff4 g₁ E₁ z k f d * syncFrameCurv4 g₁ E₁ z a b c k -
            syncRotCoeff4 g₂ E₂ z k f d * syncFrameCurv4 g₂ E₂ z a b c k))) * F_z c' d'| ≤
        64 * M_bg * J0 := by
      rw [Finset.sum_mul]
      calc |∑ k : Fin 4,
            (((syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d -
               syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d) +
              (syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d -
               syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d) +
              (syncRotCoeff4 g₁ E₁ z k f c * syncFrameCurv4 g₁ E₁ z a b k d -
               syncRotCoeff4 g₂ E₂ z k f c * syncFrameCurv4 g₂ E₂ z a b k d) +
              (syncRotCoeff4 g₁ E₁ z k f d * syncFrameCurv4 g₁ E₁ z a b c k -
               syncRotCoeff4 g₂ E₂ z k f d * syncFrameCurv4 g₂ E₂ z a b c k)) * F_z c' d')|
          ≤ ∑ k : Fin 4,
            |((syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d -
               syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d) +
              (syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d -
               syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d) +
              (syncRotCoeff4 g₁ E₁ z k f c * syncFrameCurv4 g₁ E₁ z a b k d -
               syncRotCoeff4 g₂ E₂ z k f c * syncFrameCurv4 g₂ E₂ z a b k d) +
              (syncRotCoeff4 g₁ E₁ z k f d * syncFrameCurv4 g₁ E₁ z a b c k -
               syncRotCoeff4 g₂ E₂ z k f d * syncFrameCurv4 g₂ E₂ z a b c k)) * F_z c' d'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 4, (16 * M_bg * J0) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hexp4 :
                ((syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d -
                  syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d) +
                 (syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d -
                  syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d) +
                 (syncRotCoeff4 g₁ E₁ z k f c * syncFrameCurv4 g₁ E₁ z a b k d -
                  syncRotCoeff4 g₂ E₂ z k f c * syncFrameCurv4 g₂ E₂ z a b k d) +
                 (syncRotCoeff4 g₁ E₁ z k f d * syncFrameCurv4 g₁ E₁ z a b c k -
                  syncRotCoeff4 g₂ E₂ z k f d * syncFrameCurv4 g₂ E₂ z a b c k)) * F_z c' d' =
                (syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d -
                 syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d) * F_z c' d' +
                (syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d -
                 syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d) * F_z c' d' +
                (syncRotCoeff4 g₁ E₁ z k f c * syncFrameCurv4 g₁ E₁ z a b k d -
                 syncRotCoeff4 g₂ E₂ z k f c * syncFrameCurv4 g₂ E₂ z a b k d) * F_z c' d' +
                (syncRotCoeff4 g₁ E₁ z k f d * syncFrameCurv4 g₁ E₁ z a b c k -
                 syncRotCoeff4 g₂ E₂ z k f d * syncFrameCurv4 g₂ E₂ z a b c k) * F_z c' d' := by ring
            rw [hexp4]
            have hb1 := hbilin_diff (hγ_bd k f a).1 (hγ_bd k f a).2 (hR₁_bd k b c d)
              (hcomp_γ k f a) (hcomp_R k b c d)
            have hb2 := hbilin_diff (hγ_bd k f b).1 (hγ_bd k f b).2 (hR₁_bd a k c d)
              (hcomp_γ k f b) (hcomp_R a k c d)
            have hb3 := hbilin_diff (hγ_bd k f c).1 (hγ_bd k f c).2 (hR₁_bd a b k d)
              (hcomp_γ k f c) (hcomp_R a b k d)
            have hb4 := hbilin_diff (hγ_bd k f d).1 (hγ_bd k f d).2 (hR₁_bd a b c k)
              (hcomp_γ k f d) (hcomp_R a b c k)
            have ht1 := abs_add_le
              ((syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d -
                syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d) * F_z c' d' +
               (syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d -
                syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d) * F_z c' d' +
               (syncRotCoeff4 g₁ E₁ z k f c * syncFrameCurv4 g₁ E₁ z a b k d -
                syncRotCoeff4 g₂ E₂ z k f c * syncFrameCurv4 g₂ E₂ z a b k d) * F_z c' d')
              ((syncRotCoeff4 g₁ E₁ z k f d * syncFrameCurv4 g₁ E₁ z a b c k -
                syncRotCoeff4 g₂ E₂ z k f d * syncFrameCurv4 g₂ E₂ z a b c k) * F_z c' d')
            have ht2 := abs_add_le
              ((syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d -
                syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d) * F_z c' d' +
               (syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d -
                syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d) * F_z c' d')
              ((syncRotCoeff4 g₁ E₁ z k f c * syncFrameCurv4 g₁ E₁ z a b k d -
                syncRotCoeff4 g₂ E₂ z k f c * syncFrameCurv4 g₂ E₂ z a b k d) * F_z c' d')
            have ht3 := abs_add_le
              ((syncRotCoeff4 g₁ E₁ z k f a * syncFrameCurv4 g₁ E₁ z k b c d -
                syncRotCoeff4 g₂ E₂ z k f a * syncFrameCurv4 g₂ E₂ z k b c d) * F_z c' d')
              ((syncRotCoeff4 g₁ E₁ z k f b * syncFrameCurv4 g₁ E₁ z a k c d -
                syncRotCoeff4 g₂ E₂ z k f b * syncFrameCurv4 g₂ E₂ z a k c d) * F_z c' d')
            linarith
        _ = 64 * M_bg * J0 := by simp; ring
    have hμ_bd :
        |(∑ μ : Fin 4, syncFrameDiff4 E₁ E₂ z μ f *
          pderivE4 μ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z) * F_z c' d'| ≤
        8 * M_bg * J0 := by
      rw [Finset.sum_mul]
      calc |∑ μ : Fin 4, (syncFrameDiff4 E₁ E₂ z μ f *
              pderivE4 μ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z * F_z c' d')|
          ≤ ∑ μ : Fin 4, |syncFrameDiff4 E₁ E₂ z μ f *
              pderivE4 μ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z * F_z c' d'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _μ : Fin 4, (2 * M_bg * J0) := by
            refine Finset.sum_le_sum fun μ _ => ?_
            have hrw : syncFrameDiff4 E₁ E₂ z μ f *
                pderivE4 μ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z * F_z c' d' =
                pderivE4 μ (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z *
                  (syncFrameDiff4 E₁ E₂ z μ f * F_z c' d') := by ring
            rw [hrw, abs_mul]
            have hm := mul_le_mul (hdR₂_bd μ a b c d) (hprod_le (hcomp_E μ f) hF_sq)
              (abs_nonneg _) hM_bg_pos.le
            linarith
        _ = 8 * M_bg * J0 := by simp; ring
    linarith
  have hdiv_cancel : ∀ d : Fin 4,
      (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF_z f c d) =
      ∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * Err f c d := by
    intro d
    simp_rw [hDF_decomp]
    have hsplit :
        (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c *
          ((syncFrameCovCurv4 g₁ E₁ z f a b c d - syncFrameCovCurv4 g₂ E₂ z f a b c d) +
           Err f c d)) =
        (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * syncFrameCovCurv4 g₁ E₁ z f a b c d) -
        (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * syncFrameCovCurv4 g₂ E₂ z f a b c d) +
        (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * Err f c d) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit, hDR₁_div a b d, hDR₂_div a b d, sub_zero, zero_add]
  have hcurl_cancel : ∀ κ σ : Fin 4,
      DF_z 0 κ σ + DF_z κ σ 0 + DF_z σ 0 κ =
      Err 0 κ σ + Err κ σ 0 + Err σ 0 κ := by
    intro κ σ
    rw [hDF_decomp 0 κ σ, hDF_decomp κ σ 0, hDF_decomp σ 0 κ]
    have hb1 := hDR₁_bianchi 0 a b κ σ
    have hb2 := hDR₂_bianchi 0 a b κ σ
    linarith
  have hη_le1 : ∀ c d : Fin 4, |etaMat4 c d| ≤ 1 := by
    intro c d
    dsimp only [etaMat4, minkowskiMetric4]
    fin_cases c <;> fin_cases d <;> norm_num
  have hdiv_part_bd :
      |∑ d : Fin 4, ∑ σ : Fin 4,
        etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF_z f c d) * F_z 0 σ| ≤
      18432 * M_bg * J0 := by
    simp_rw [hdiv_cancel]
    calc |∑ d : Fin 4, ∑ σ : Fin 4,
            etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * Err f c d) * F_z 0 σ|
        ≤ ∑ d : Fin 4, ∑ σ : Fin 4,
            |etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * Err f c d) * F_z 0 σ| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d : Fin 4, ∑ _σ : Fin 4, (1152 * M_bg * J0) := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun σ _ => ?_
          have hrw : etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * Err f c d) * F_z 0 σ =
              etaMat4 d σ * ∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * (Err f c d * F_z 0 σ) := by
            rw [mul_assoc]
            refine congrArg (etaMat4 d σ * ·) ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
          rw [hrw, abs_mul]
          have hin_bd : |∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * (Err f c d * F_z 0 σ)| ≤
              1152 * M_bg * J0 := by
            calc |∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * (Err f c d * F_z 0 σ)|
                ≤ ∑ f : Fin 4, ∑ c : Fin 4, |etaMat4 f c * (Err f c d * F_z 0 σ)| := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f _ => ?_)
                  exact Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _f : Fin 4, ∑ _c : Fin 4, (72 * M_bg * J0) := by
                  refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun c _ => ?_
                  rw [abs_mul]
                  have hm := mul_le_mul (hη_le1 f c) (hErr_prod_bd f c d 0 σ)
                    (abs_nonneg _) zero_le_one
                  rwa [one_mul] at hm
              _ = 1152 * M_bg * J0 := by simp; ring
          have hm := mul_le_mul (hη_le1 d σ) hin_bd (abs_nonneg _) zero_le_one
          rwa [one_mul] at hm
      _ = 18432 * M_bg * J0 := by simp; ring
  have hcurl_part_bd :
      |(1 / 2 : ℝ) * (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        etaMat4 c κ * etaMat4 d σ * F_z c d *
          (DF_z 0 κ σ + DF_z κ σ 0 + DF_z σ 0 κ))| ≤
      27648 * M_bg * J0 := by
    simp_rw [hcurl_cancel]
    rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hsum4_bd :
        |∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          etaMat4 c κ * etaMat4 d σ * F_z c d *
            (Err 0 κ σ + Err κ σ 0 + Err σ 0 κ)| ≤
        55296 * M_bg * J0 := by
      calc |∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              etaMat4 c κ * etaMat4 d σ * F_z c d * (Err 0 κ σ + Err κ σ 0 + Err σ 0 κ)|
          ≤ ∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              |etaMat4 c κ * etaMat4 d σ * F_z c d * (Err 0 κ σ + Err κ σ 0 + Err σ 0 κ)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun κ _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : Fin 4, ∑ _d : Fin 4, ∑ _κ : Fin 4, ∑ _σ : Fin 4, (216 * M_bg * J0) := by
            refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ =>
              Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun σ _ => ?_
            have hrw : etaMat4 c κ * etaMat4 d σ * F_z c d * (Err 0 κ σ + Err κ σ 0 + Err σ 0 κ) =
                (etaMat4 c κ * etaMat4 d σ) *
                  (Err 0 κ σ * F_z c d + Err κ σ 0 * F_z c d + Err σ 0 κ * F_z c d) := by ring
            rw [hrw, abs_mul]
            have hη2 : |etaMat4 c κ * etaMat4 d σ| ≤ 1 := by
              rw [abs_mul]
              have hm := mul_le_mul (hη_le1 c κ) (hη_le1 d σ) (abs_nonneg _) zero_le_one
              rwa [one_mul] at hm
            have h3_bd : |Err 0 κ σ * F_z c d + Err κ σ 0 * F_z c d + Err σ 0 κ * F_z c d| ≤
                216 * M_bg * J0 := by
              have ht1 := abs_add_le (Err 0 κ σ * F_z c d + Err κ σ 0 * F_z c d) (Err σ 0 κ * F_z c d)
              have ht2 := abs_add_le (Err 0 κ σ * F_z c d) (Err κ σ 0 * F_z c d)
              have he1 := hErr_prod_bd 0 κ σ c d
              have he2 := hErr_prod_bd κ σ 0 c d
              have he3 := hErr_prod_bd σ 0 κ c d
              linarith
            have hm := mul_le_mul hη2 h3_bd (abs_nonneg _) zero_le_one
            rwa [one_mul] at hm
        _ = 55296 * M_bg * J0 := by simp; ring
    linarith
  have hsec_bd :
      |- (∑ d : Fin 4, ∑ σ : Fin 4,
            etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF_z f c d) * F_z 0 σ) +
       (1 / 2 : ℝ) * (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            etaMat4 c κ * etaMat4 d σ * F_z c d * (DF_z 0 κ σ + DF_z κ σ 0 + DF_z σ 0 κ))| ≤
      46080 * M_bg * J0 := by
    have ht := abs_add_le
      (- (∑ d : Fin 4, ∑ σ : Fin 4,
          etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF_z f c d) * F_z 0 σ))
      ((1 / 2 : ℝ) * (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          etaMat4 c κ * etaMat4 d σ * F_z c d * (DF_z 0 κ σ + DF_z κ σ 0 + DF_z σ 0 κ)))
    rw [abs_neg] at ht
    linarith
  have htot_ab := abs_add_le
    (∑ f : Fin 4, (∑ μ : Fin 4, pderivE4 μ (fun q => E₁ q μ f) z) *
      syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z f)
    (- (∑ d : Fin 4, ∑ σ : Fin 4,
          etaMat4 d σ * (∑ f : Fin 4, ∑ c : Fin 4, etaMat4 f c * DF_z f c d) * F_z 0 σ) +
     (1 / 2 : ℝ) * (∑ c : Fin 4, ∑ d : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          etaMat4 c κ * etaMat4 d σ * F_z c d * (DF_z 0 κ σ + DF_z κ σ 0 + DF_z σ 0 κ)))
  nlinarith [htot_ab, hfirst_bd, hsec_bd, hM_bg_pos, hJ0_nn]

/-- Vanishing of `syncDiffTotalCurrent4` on the initial slab `z 0 ≤ u₀`, since `E₁ = E₂` and
`g₂ = g₁` on the open neighborhood `{z ∈ U_box | z 0 < u₀ + δ_W}`. -/
private lemma sync_diff_total_current_zero_low
    {U_box : Set SpacetimePt4} {u₀ δ_W : ℝ}
    (hU_open : IsOpen U_box) (hδ_pos : 0 < δ_W)
    {g₁ g₂ : Sym2Field4}
    {E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hE_eq_low : ∀ z ∈ U_box, z 0 < u₀ + δ_W → E₁ z = E₂ z)
    (hg_eq_low : ∀ z ∈ U_box, z 0 < u₀ + δ_W → g₂ z = g₁ z)
    (hJ_tot_0_eq : ∀ z ∈ U_box,
      syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 =
        syncNormSqE4 E₁ E₂ z + syncNormSqRot4 g₁ g₂ E₁ E₂ z +
        (1 / 2 : ℝ) * syncNormSqCurv4 g₁ g₂ E₁ E₂ z) :
    ∀ z ∈ U_box, z 0 ≤ u₀ → syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 = 0 := by
  intro z hz hz0
  have hlt : z 0 < u₀ + δ_W := by linarith
  have hopen_low : IsOpen {q : SpacetimePt4 | q ∈ U_box ∧ q 0 < u₀ + δ_W} :=
    hU_open.inter (isOpen_lt (coordCLM4 0).continuous continuous_const)
  have hev_E : E₁ =ᶠ[nhds z] E₂ := by
    filter_upwards [hopen_low.mem_nhds ⟨hz, hlt⟩] with q hq
    exact hE_eq_low q hq.1 hq.2
  have hev_g : g₂ =ᶠ[nhds z] g₁ := by
    filter_upwards [hopen_low.mem_nhds ⟨hz, hlt⟩] with q hq
    exact hg_eq_low q hq.1 hq.2
  have hpdE_eq : ∀ μ α b : Fin 4,
      pderivE4 μ (fun q => E₁ q α b) z = pderivE4 μ (fun q => E₂ q α b) z := by
    intro μ α b
    have hev_ab : (fun q => E₁ q α b) =ᶠ[nhds z] (fun q => E₂ q α b) :=
      hev_E.mono fun q hq => congrFun (congrFun hq α) b
    unfold pderivE4; rw [hev_ab.fderiv_eq]
  have hpdg_eq : ∀ μ α β : Fin 4,
      pderivE4 μ (fun q => g₂ q α β) z = pderivE4 μ (fun q => g₁ q α β) z := by
    intro μ α β
    have hev_ab : (fun q => g₂ q α β) =ᶠ[nhds z] (fun q => g₁ q α β) :=
      hev_g.mono fun q hq => congrFun (congrFun hq α) β
    unfold pderivE4; rw [hev_ab.fderiv_eq]
  have hΓ12 : ∀ ρ α β : Fin 4, christoffel4 g₂ z ρ α β = christoffel4 g₁ z ρ α β := by
    intro ρ α β; unfold christoffel4
    have hinv_eq : (g₂ z)⁻¹ = (g₁ z)⁻¹ := congrArg Inv.inv (hg_eq_low z hz hlt)
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun σ _ => ?_)
    rw [congrFun (congrFun hinv_eq ρ) σ, hpdg_eq α β σ, hpdg_eq β α σ, hpdg_eq σ α β]
  have hev_Γ : ∀ ρ α β : Fin 4,
      (fun q => christoffel4 g₂ q ρ α β) =ᶠ[nhds z] (fun q => christoffel4 g₁ q ρ α β) := by
    intro ρ α β
    filter_upwards [hopen_low.mem_nhds ⟨hz, hlt⟩] with q hq
    have hev_gq : g₂ =ᶠ[nhds q] g₁ := by
      filter_upwards [hopen_low.mem_nhds hq] with w hw
      exact hg_eq_low w hw.1 hw.2
    have hpd_q : ∀ μ α' β' : Fin 4,
        pderivE4 μ (fun w => g₂ w α' β') q = pderivE4 μ (fun w => g₁ w α' β') q := by
      intro μ α' β'
      have he : (fun w => g₂ w α' β') =ᶠ[nhds q] (fun w => g₁ w α' β') :=
        hev_gq.mono fun w hw => congrFun (congrFun hw α') β'
      unfold pderivE4; rw [he.fderiv_eq]
    unfold christoffel4
    have hinv_q : (g₂ q)⁻¹ = (g₁ q)⁻¹ := congrArg Inv.inv (hg_eq_low q hq.1 hq.2)
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun σ _ => ?_)
    rw [congrFun (congrFun hinv_q ρ) σ, hpd_q α β σ, hpd_q β α σ, hpd_q σ α β]
  have hRC12 : ∀ τ σ α β : Fin 4, riemannCov4 g₂ z τ σ α β = riemannCov4 g₁ z τ σ α β := by
    intro τ σ α β
    unfold riemannCov4
    rw [hg_eq_low z hz hlt]
    refine Finset.sum_congr rfl fun ρ _ => congrArg (g₁ z τ ρ * ·) ?_
    unfold riemann4
    have hp1 : pderivE4 α (fun q => christoffel4 g₂ q ρ β σ) z =
        pderivE4 α (fun q => christoffel4 g₁ q ρ β σ) z := by
      unfold pderivE4; rw [(hev_Γ ρ β σ).fderiv_eq]
    have hp2 : pderivE4 β (fun q => christoffel4 g₂ q ρ α σ) z =
        pderivE4 β (fun q => christoffel4 g₁ q ρ α σ) z := by
      unfold pderivE4; rw [(hev_Γ ρ α σ).fderiv_eq]
    rw [hp1, hp2]
    simp_rw [hΓ12]
  have hE_z := hE_eq_low z hz hlt
  have hg_z := hg_eq_low z hz hlt
  have hΔE0 : syncNormSqE4 E₁ E₂ z = 0 := by
    unfold syncNormSqE4 syncFrameDiff4; simp [hE_z]
  have hΔγ0 : syncNormSqRot4 g₁ g₂ E₁ E₂ z = 0 := by
    unfold syncNormSqRot4 syncRotDiff4 syncRotCoeff4 syncCoframe4
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    simp_rw [hE_z, hg_z, hpdE_eq, hΓ12]; ring
  have hΔR0 : syncNormSqCurv4 g₁ g₂ E₁ E₂ z = 0 := by
    unfold syncNormSqCurv4 syncCurvDiff4 syncFrameCurv4
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    simp_rw [hE_z, hRC12]; ring
  rw [hJ_tot_0_eq z hz, hΔE0, hΔγ0, hΔR0]; ring

/-- Pointwise divergence bound for the ODE transport difference current `syncDiffOdeCurrent4`. -/
private lemma sync_diff_ode_current_div_bound
    {U_box : Set SpacetimePt4} (hU_open : IsOpen U_box)
    {g₁ g₂ : Sym2Field4}
    {E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    {z : SpacetimePt4} (hz : z ∈ U_box)
    {M_bg J0 : ℝ} (hM_bg_ge1 : (1 : ℝ) ≤ M_bg) (hJ0_nn : 0 ≤ J0)
    (hE₁_cd : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => E₁ q μ a) U_box)
    (hE₂_cd : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => E₂ q μ a) U_box)
    (hγ₁_cd : ∀ c a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => syncRotCoeff4 g₁ E₁ q c a b) U_box)
    (hγ₂_cd : ∀ c a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => syncRotCoeff4 g₂ E₂ q c a b) U_box)
    (hE₁_ode : ∀ α a : Fin 4,
      pderivE4 0 (fun q => E₁ q α a) z = - ∑ c : Fin 4, E₁ z α c * syncRotCoeff4 g₁ E₁ z c a 0)
    (hE₂_ode : ∀ α a : Fin 4,
      pderivE4 0 (fun q => E₂ q α a) z = - ∑ c : Fin 4, E₂ z α c * syncRotCoeff4 g₂ E₂ z c a 0)
    (hγ₁_ode : ∀ c a b : Fin 4,
      pderivE4 0 (fun q => syncRotCoeff4 g₁ E₁ q c a b) z =
        etaMat4 c c * syncFrameCurv4 g₁ E₁ z 0 a c b -
        ∑ d : Fin 4, syncRotCoeff4 g₁ E₁ z d a 0 * syncRotCoeff4 g₁ E₁ z c d b)
    (hγ₂_ode : ∀ c a b : Fin 4,
      pderivE4 0 (fun q => syncRotCoeff4 g₂ E₂ q c a b) z =
        etaMat4 c c * syncFrameCurv4 g₂ E₂ z 0 a c b -
        ∑ d : Fin 4, syncRotCoeff4 g₂ E₂ z d a 0 * syncRotCoeff4 g₂ E₂ z c d b)
    (hE₂_bd : ∀ α a : Fin 4, |E₂ z α a| ≤ M_bg)
    (hγ_bd : ∀ c a b : Fin 4,
      |syncRotCoeff4 g₁ E₁ z c a b| ≤ M_bg ∧ |syncRotCoeff4 g₂ E₂ z c a b| ≤ M_bg)
    (hcomp_E : ∀ α a : Fin 4, (syncFrameDiff4 E₁ E₂ z α a) ^ 2 ≤ 2 * J0)
    (hcomp_γ : ∀ c a b : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b) ^ 2 ≤ 2 * J0)
    (hcomp_R : ∀ a b c d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2 ≤ 2 * J0) :
    (∀ μ : Fin 4, DifferentiableAt ℝ (fun q => syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ q μ) z) ∧
    |∑ μ : Fin 4, pderivE4 μ (fun q => syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ q μ) z| ≤
    3500 * M_bg * J0 := by
  have hM_bg_pos : 0 < M_bg := lt_of_lt_of_le zero_lt_one hM_bg_ge1
  have hprod_le : ∀ {X Y : ℝ}, X ^ 2 ≤ 2 * J0 → Y ^ 2 ≤ 2 * J0 → |X * Y| ≤ 2 * J0 := by
    intro X Y hX hY
    rw [abs_mul]
    nlinarith [sq_nonneg (|X| - |Y|), sq_abs X, sq_abs Y]
  have hΔE_diff : ∀ α a : Fin 4, DifferentiableAt ℝ (fun q => syncFrameDiff4 E₁ E₂ q α a) z :=
    fun α a => (((hE₁_cd α a).sub (hE₂_cd α a)).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
  have hΔγ_diff : ∀ c a b : Fin 4, DifferentiableAt ℝ (fun q => syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) z :=
    fun c a b => (((hγ₁_cd c a b).sub (hγ₂_cd c a b)).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
  have hΔE_sq_diff : ∀ α a : Fin 4, DifferentiableAt ℝ (fun q => (syncFrameDiff4 E₁ E₂ q α a) ^ 2) z := by
    intro α a
    have hm := (hΔE_diff α a).fun_mul (hΔE_diff α a)
    simpa only [sq] using hm
  have hΔγ_sq_diff : ∀ c a b : Fin 4, DifferentiableAt ℝ (fun q => (syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) ^ 2) z := by
    intro c a b
    have hm := (hΔγ_diff c a b).fun_mul (hΔγ_diff c a b)
    simpa only [sq] using hm
  have hJ_ode_diff : ∀ μ : Fin 4,
      DifferentiableAt ℝ (fun q => syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ q μ) z := by
    intro μ
    unfold syncDiffOdeCurrent4 syncNormSqE4 syncNormSqRot4
    exact (((DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun a _ =>
        hΔE_sq_diff α a).fun_add
      (DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun a _ =>
        DifferentiableAt.fun_sum fun b _ => hΔγ_sq_diff c a b)).mul_const _)
  refine ⟨hJ_ode_diff, ?_⟩
  have hμ_ne0 : ∀ μ : Fin 4, μ ≠ 0 →
      pderivE4 μ (fun q => syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ q μ) z = 0 := by
    intro μ hne
    have hfn : (fun q => syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ q μ) = fun _ => (0 : ℝ) := by
      funext q; simp [syncDiffOdeCurrent4, syncUnitE0, hne]
    rw [hfn]; exact pderivE4_const μ 0 z
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · have hfn0 : (fun q => syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ q 0) =
        fun q => syncNormSqE4 E₁ E₂ q + syncNormSqRot4 g₁ g₂ E₁ E₂ q := by
      funext q; simp [syncDiffOdeCurrent4, syncUnitE0]
    rw [hfn0]
    have hdE_sq : DifferentiableAt ℝ (syncNormSqE4 E₁ E₂) z :=
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun a _ => hΔE_sq_diff α a
    have hdγ_sq : DifferentiableAt ℝ (syncNormSqRot4 g₁ g₂ E₁ E₂) z :=
      DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun a _ =>
        DifferentiableAt.fun_sum fun b _ => hΔγ_sq_diff c a b
    rw [pderivE4_add hdE_sq hdγ_sq 0]
    have hpd_E : pderivE4 0 (syncNormSqE4 E₁ E₂) z =
        ∑ α : Fin 4, ∑ a : Fin 4,
          2 * syncFrameDiff4 E₁ E₂ z α a * pderivE4 0 (fun q => syncFrameDiff4 E₁ E₂ q α a) z := by
      unfold syncNormSqE4
      rw [pderivE4_finset_sum Finset.univ (fun α _ =>
        DifferentiableAt.fun_sum fun a _ => hΔE_sq_diff α a) 0]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [pderivE4_finset_sum Finset.univ (fun a _ => hΔE_sq_diff α a) 0]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : (fun q => (syncFrameDiff4 E₁ E₂ q α a) ^ 2) =
          fun q => syncFrameDiff4 E₁ E₂ q α a * syncFrameDiff4 E₁ E₂ q α a := by
        funext q; exact sq _
      rw [hsq, pderivE4_mul (hΔE_diff α a) (hΔE_diff α a) 0]; ring
    have hpd_γ : pderivE4 0 (syncNormSqRot4 g₁ g₂ E₁ E₂) z =
        ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          2 * syncRotDiff4 g₁ g₂ E₁ E₂ z c a b *
            pderivE4 0 (fun q => syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) z := by
      unfold syncNormSqRot4
      rw [pderivE4_finset_sum Finset.univ (fun c _ =>
        DifferentiableAt.fun_sum fun a _ =>
          DifferentiableAt.fun_sum fun b _ => hΔγ_sq_diff c a b) 0]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [pderivE4_finset_sum Finset.univ (fun a _ =>
        DifferentiableAt.fun_sum fun b _ => hΔγ_sq_diff c a b) 0]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pderivE4_finset_sum Finset.univ (fun b _ => hΔγ_sq_diff c a b) 0]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsq : (fun q => (syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) ^ 2) =
          fun q => syncRotDiff4 g₁ g₂ E₁ E₂ q c a b * syncRotDiff4 g₁ g₂ E₁ E₂ q c a b := by
        funext q; exact sq _
      rw [hsq, pderivE4_mul (hΔγ_diff c a b) (hΔγ_diff c a b) 0]; ring
    rw [hpd_E, hpd_γ]
    have halg_bilin : ∀ (x : ℝ) (u v w t : Fin 4 → ℝ),
        2 * x * (- ∑ c : Fin 4, (u c * v c + w c * t c)) =
        - ∑ c : Fin 4, (2 * v c * (x * u c) + 2 * w c * (x * t c)) := by
      intro x u v w t; simp only [Fin.sum_univ_four]; ring
    have hbd_E :
        |∑ α : Fin 4, ∑ a : Fin 4,
          2 * syncFrameDiff4 E₁ E₂ z α a * pderivE4 0 (fun q => syncFrameDiff4 E₁ E₂ q α a) z| ≤
        512 * M_bg * J0 := by
      calc |∑ α : Fin 4, ∑ a : Fin 4,
            2 * syncFrameDiff4 E₁ E₂ z α a * pderivE4 0 (fun q => syncFrameDiff4 E₁ E₂ q α a) z|
          ≤ ∑ α : Fin 4, ∑ a : Fin 4,
            |2 * syncFrameDiff4 E₁ E₂ z α a * pderivE4 0 (fun q => syncFrameDiff4 E₁ E₂ q α a) z| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _α : Fin 4, ∑ _a : Fin 4, (32 * M_bg * J0) := by
            refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => ?_
            have hsub_ode : pderivE4 0 (fun q => syncFrameDiff4 E₁ E₂ q α a) z =
                - ∑ c : Fin 4, (syncFrameDiff4 E₁ E₂ z α c * syncRotCoeff4 g₁ E₁ z c a 0 +
                               E₂ z α c * syncRotDiff4 g₁ g₂ E₁ E₂ z c a 0) := by
              have hfn : (fun q => syncFrameDiff4 E₁ E₂ q α a) = fun q => E₁ q α a - E₂ q α a := rfl
              rw [hfn, pderivE4_sub
                    (((hE₁_cd α a).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp))
                    (((hE₂_cd α a).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)) 0,
                  hE₁_ode α a, hE₂_ode α a]
              unfold syncFrameDiff4 syncRotDiff4
              simp only [Fin.sum_univ_four]; ring
            rw [hsub_ode, halg_bilin, abs_neg]
            calc |∑ c : Fin 4, (2 * syncRotCoeff4 g₁ E₁ z c a 0 *
                      (syncFrameDiff4 E₁ E₂ z α a * syncFrameDiff4 E₁ E₂ z α c) +
                    2 * E₂ z α c *
                      (syncFrameDiff4 E₁ E₂ z α a * syncRotDiff4 g₁ g₂ E₁ E₂ z c a 0))|
                ≤ ∑ c : Fin 4, (2 * |syncRotCoeff4 g₁ E₁ z c a 0| *
                      |syncFrameDiff4 E₁ E₂ z α a * syncFrameDiff4 E₁ E₂ z α c| +
                    2 * |E₂ z α c| *
                      |syncFrameDiff4 E₁ E₂ z α a * syncRotDiff4 g₁ g₂ E₁ E₂ z c a 0|) := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
                  refine le_trans (abs_add_le _ _) ?_
                  simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
              _ ≤ ∑ _c : Fin 4, (2 * M_bg * (2 * J0) + 2 * M_bg * (2 * J0)) := by
                  refine Finset.sum_le_sum fun c _ => add_le_add ?_ ?_
                  · exact mul_le_mul (mul_le_mul_of_nonneg_left (hγ_bd c a 0).1 (by norm_num))
                      (hprod_le (hcomp_E α a) (hcomp_E α c)) (abs_nonneg _) (by positivity)
                  · exact mul_le_mul (mul_le_mul_of_nonneg_left (hE₂_bd α c) (by norm_num))
                      (hprod_le (hcomp_E α a) (hcomp_γ c a 0)) (abs_nonneg _) (by positivity)
              _ = 32 * M_bg * J0 := by simp; ring
        _ = 512 * M_bg * J0 := by simp; ring
    have hbd_γ :
        |∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          2 * syncRotDiff4 g₁ g₂ E₁ E₂ z c a b *
            pderivE4 0 (fun q => syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) z| ≤
        2500 * M_bg * J0 := by
      calc |∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            2 * syncRotDiff4 g₁ g₂ E₁ E₂ z c a b *
              pderivE4 0 (fun q => syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) z|
          ≤ ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            |2 * syncRotDiff4 g₁ g₂ E₁ E₂ z c a b *
              pderivE4 0 (fun q => syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) z| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4, ((32 * M_bg + 4) * J0) := by
            refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun b _ => ?_
            have hsub_γ : pderivE4 0 (fun q => syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) z =
                etaMat4 c c * syncCurvDiff4 g₁ g₂ E₁ E₂ z 0 a c b -
                ∑ d : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z d a 0 * syncRotCoeff4 g₁ E₁ z c d b +
                             syncRotCoeff4 g₂ E₂ z d a 0 * syncRotDiff4 g₁ g₂ E₁ E₂ z c d b) := by
              have hfn : (fun q => syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) =
                  fun q => syncRotCoeff4 g₁ E₁ q c a b - syncRotCoeff4 g₂ E₂ q c a b := rfl
              rw [hfn, pderivE4_sub
                    (((hγ₁_cd c a b).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp))
                    (((hγ₂_cd c a b).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)) 0,
                  hγ₁_ode c a b, hγ₂_ode c a b]
              unfold syncRotDiff4 syncCurvDiff4
              simp only [Fin.sum_univ_four]; ring
            rw [hsub_γ]
            have hη_abs : |etaMat4 c c| = 1 := by
              dsimp only [etaMat4, minkowskiMetric4]; fin_cases c <;> norm_num
            have hsplit_abs :
                |2 * syncRotDiff4 g₁ g₂ E₁ E₂ z c a b *
                  (etaMat4 c c * syncCurvDiff4 g₁ g₂ E₁ E₂ z 0 a c b -
                    ∑ d : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z d a 0 * syncRotCoeff4 g₁ E₁ z c d b +
                                 syncRotCoeff4 g₂ E₂ z d a 0 * syncRotDiff4 g₁ g₂ E₁ E₂ z c d b))| ≤
                2 * |syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncCurvDiff4 g₁ g₂ E₁ E₂ z 0 a c b| +
                ∑ d : Fin 4,
                  (2 * |syncRotCoeff4 g₁ E₁ z c d b| *
                    |syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncRotDiff4 g₁ g₂ E₁ E₂ z d a 0| +
                   2 * |syncRotCoeff4 g₂ E₂ z d a 0| *
                    |syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncRotDiff4 g₁ g₂ E₁ E₂ z c d b|) := by
              have hrw :
                  2 * syncRotDiff4 g₁ g₂ E₁ E₂ z c a b *
                    (etaMat4 c c * syncCurvDiff4 g₁ g₂ E₁ E₂ z 0 a c b -
                      ∑ d : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z d a 0 * syncRotCoeff4 g₁ E₁ z c d b +
                                   syncRotCoeff4 g₂ E₂ z d a 0 * syncRotDiff4 g₁ g₂ E₁ E₂ z c d b)) =
                  2 * etaMat4 c c * (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncCurvDiff4 g₁ g₂ E₁ E₂ z 0 a c b) -
                  ∑ d : Fin 4,
                    (2 * syncRotCoeff4 g₁ E₁ z c d b *
                      (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncRotDiff4 g₁ g₂ E₁ E₂ z d a 0) +
                     2 * syncRotCoeff4 g₂ E₂ z d a 0 *
                      (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncRotDiff4 g₁ g₂ E₁ E₂ z c d b)) := by
                simp only [Fin.sum_univ_four]; ring
              rw [hrw]
              refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
              · simp only [abs_mul, hη_abs, show |(2 : ℝ)| = 2 by norm_num]; linarith
              · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
                refine le_trans (abs_add_le _ _) ?_
                simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
            refine le_trans hsplit_abs ?_
            have h0 : 2 * |syncRotDiff4 g₁ g₂ E₁ E₂ z c a b *
                syncCurvDiff4 g₁ g₂ E₁ E₂ z 0 a c b| ≤ 4 * J0 := by
              have hp := hprod_le (hcomp_γ c a b) (hcomp_R 0 a c b)
              linarith
            have hd_sum :
                (∑ d : Fin 4,
                  (2 * |syncRotCoeff4 g₁ E₁ z c d b| *
                    |syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncRotDiff4 g₁ g₂ E₁ E₂ z d a 0| +
                   2 * |syncRotCoeff4 g₂ E₂ z d a 0| *
                    |syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncRotDiff4 g₁ g₂ E₁ E₂ z c d b|)) ≤
                32 * M_bg * J0 := by
              calc ∑ d : Fin 4,
                    (2 * |syncRotCoeff4 g₁ E₁ z c d b| *
                      |syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncRotDiff4 g₁ g₂ E₁ E₂ z d a 0| +
                     2 * |syncRotCoeff4 g₂ E₂ z d a 0| *
                      |syncRotDiff4 g₁ g₂ E₁ E₂ z c a b * syncRotDiff4 g₁ g₂ E₁ E₂ z c d b|)
                  ≤ ∑ _d : Fin 4, (2 * M_bg * (2 * J0) + 2 * M_bg * (2 * J0)) := by
                    refine Finset.sum_le_sum fun d _ => add_le_add ?_ ?_
                    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hγ_bd c d b).1 (by norm_num))
                        (hprod_le (hcomp_γ c a b) (hcomp_γ d a 0)) (abs_nonneg _) (by positivity)
                    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hγ_bd d a 0).2 (by norm_num))
                        (hprod_le (hcomp_γ c a b) (hcomp_γ c d b)) (abs_nonneg _) (by positivity)
                _ = 32 * M_bg * J0 := by simp; ring
            linarith
        _ = 64 * (32 * M_bg + 4) * J0 := by simp; ring
        _ ≤ 2500 * M_bg * J0 := by nlinarith [hM_bg_ge1, hJ0_nn]
    have htri := abs_add_le
      (∑ α : Fin 4, ∑ a : Fin 4,
        2 * syncFrameDiff4 E₁ E₂ z α a * pderivE4 0 (fun q => syncFrameDiff4 E₁ E₂ q α a) z)
      (∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        2 * syncRotDiff4 g₁ g₂ E₁ E₂ z c a b *
          pderivE4 0 (fun q => syncRotDiff4 g₁ g₂ E₁ E₂ q c a b) z)
    nlinarith [htri, hbd_E, hbd_γ, hM_bg_ge1, hJ0_nn]
  · intro μ _ hne; exact hμ_ne0 μ hne
  · intro h; exact (h (Finset.mem_univ 0)).elim

/-- Pointwise divergence decomposition for any total current of the form
`J_tot(q)^μ = J_ode(q)^μ + 2 * ∑_{a, b} J_pair(a, b, q)^μ`, factored out with opaque summands. -/
private lemma sync_total_current_div_split
    {J_ode : SpacetimePt4 → Fin 4 → ℝ}
    {J_pair : Fin 4 → Fin 4 → SpacetimePt4 → Fin 4 → ℝ}
    {z : SpacetimePt4}
    (hode_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => J_ode q μ) z)
    (hpair_d : ∀ a b μ : Fin 4, DifferentiableAt ℝ (fun q => J_pair a b q μ) z) :
    (∑ μ : Fin 4, pderivE4 μ
      (fun q => J_ode q μ + 2 * ∑ a : Fin 4, ∑ b : Fin 4, J_pair a b q μ) z) =
    (∑ μ : Fin 4, pderivE4 μ (fun q => J_ode q μ) z) +
    2 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, pderivE4 μ (fun q => J_pair a b q μ) z := by
  have hμ : ∀ μ : Fin 4,
      pderivE4 μ (fun q => J_ode q μ + 2 * ∑ a : Fin 4, ∑ b : Fin 4, J_pair a b q μ) z =
        pderivE4 μ (fun q => J_ode q μ) z +
        2 * ∑ a : Fin 4, ∑ b : Fin 4, pderivE4 μ (fun q => J_pair a b q μ) z := by
    intro μ
    have hd_sum : DifferentiableAt ℝ (fun q => ∑ a : Fin 4, ∑ b : Fin 4, J_pair a b q μ) z :=
      DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => hpair_d a b μ
    rw [pderivE4_add (hode_d μ) (hd_sum.const_mul 2) μ, pderivE4_const_mul]
    refine congrArg (pderivE4 μ (fun q => J_ode q μ) z + ·) (congrArg (2 * ·) ?_)
    rw [pderivE4_finset_sum Finset.univ (fun a _ =>
      DifferentiableAt.fun_sum fun b _ => hpair_d a b μ) μ]
    exact Finset.sum_congr rfl fun a _ =>
      pderivE4_finset_sum Finset.univ (fun b _ => hpair_d a b μ) μ
  simp_rw [hμ, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine congrArg ((∑ μ : Fin 4, pderivE4 μ (fun q => J_ode q μ) z) + ·) (congrArg (2 * ·) ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **Future-Causal Difference Current with Linear Divergence Bound (`exists_sync_vacuum_diff_causal_current`)**:
Combines the parallel-frame evolution ODEs for `(ΔE, Δγ)` with the `E₁`-pushed-forward Minkowski
Maxwell observer currents of the `16` frame curvature `2`-forms `F_{a b}(z)(c, d) = ΔR(z)_{a b c d}`
to build a `C^∞` future-causal current `J_tot : SpacetimePt4 → Fin 4 → ℝ` on `U_box` such that:
1. `IsFutureCausalRel4 g₁ z syncUnitE0 (J_tot z)` on `U_box`,
2. `J_tot z 0 = 0 → g₂ z = g₁ z` on `U_box`,
3. `|∑ μ, pderivE4 μ (J_tot · μ) z| ≤ C_div * J_tot z 0` on compact `K_inner ⊆ U_box`,
4. `J_tot z 0 = 0` for all `z ∈ U_box` with `z 0 ≤ u₀`. -/
private lemma exists_sync_vacuum_diff_causal_current
    {W_ext U_box K_inner : Set SpacetimePt4} {u₀ δ_W : ℝ}
    (hW_open : IsOpen W_ext) (hU_open : IsOpen U_box) (hKi_comp : IsCompact K_inner)
    (hKi_sub_U : K_inner ⊆ U_box) (hU_sub_W : U_box ⊆ W_ext)
    (hδ_pos : 0 < δ_W)
    {g₁ g₂ : Sym2Field4}
    (hg₁_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₁ z μ ν) W_ext)
    (hg₂_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₂ z μ ν) W_ext)
    (hg₁_vac : SatisfiesEinsteinVacuum4 g₁ W_ext)
    (hg₂_vac : SatisfiesEinsteinVacuum4 g₂ W_ext)
    (hg₁_sync : ∀ z ∈ W_ext, g₁ z 0 0 = -1 ∧
      ∀ i : Fin 3, g₁ z 0 (spatialIdx4 i) = 0 ∧ g₁ z (spatialIdx4 i) 0 = 0)
    {E₁ E₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hE₁_cd : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => E₁ z μ a) U_box)
    (hE₂_cd : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => E₂ z μ a) U_box)
    (hE_orth : ∀ z ∈ U_box, (E₁ z)ᵀ * g₁ z * E₁ z = etaMat4 ∧ (E₂ z)ᵀ * g₂ z * E₂ z = etaMat4)
    (hE_col0 : ∀ z ∈ U_box, ∀ μ : Fin 4,
      E₁ z μ 0 = (if μ = 0 then 1 else 0) ∧ E₂ z μ 0 = (if μ = 0 then 1 else 0))
    (hE₁_row0 : ∀ z ∈ U_box, ∀ a : Fin 4, E₁ z 0 a = if a = 0 then 1 else 0)
    (hE_pd0 : ∀ z ∈ U_box, ∀ α a : Fin 4,
      pderivE4 0 (fun q => E₁ q α a) z = - ∑ β : Fin 4, christoffel4 g₁ z α 0 β * E₁ z β a ∧
      pderivE4 0 (fun q => E₂ q α a) z = - ∑ β : Fin 4, christoffel4 g₂ z α 0 β * E₂ z β a)
    (hE_eq_low : ∀ z ∈ U_box, z 0 < u₀ + δ_W → E₁ z = E₂ z)
    (hg_eq_low : ∀ z ∈ U_box, z 0 < u₀ + δ_W → g₂ z = g₁ z) :
    ∃ (C_div : ℝ) (J_tot : SpacetimePt4 → Fin 4 → ℝ),
      0 < C_div ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => J_tot z μ) U_box) ∧
      (∀ z ∈ U_box, IsFutureCausalRel4 g₁ z syncUnitE0 (J_tot z)) ∧
      (∀ z ∈ U_box, J_tot z 0 = 0 → g₂ z = g₁ z) ∧
      (∀ z ∈ K_inner, |∑ μ : Fin 4, pderivE4 μ (fun q => J_tot q μ) z| ≤ C_div * J_tot z 0) ∧
      (∀ z ∈ U_box, z 0 ≤ u₀ → J_tot z 0 = 0) := by
  obtain ⟨hlor_mink, hmink_inv, _⟩ := isLorentzianMetric4_minkowskiMetric4_univ
  obtain ⟨hγ₁_cd, hR₁_cd, hginv₁_E, hE₁_ode, hγ₁_ode, hR₁_skew, hR₁_dir, hDR₁_bianchi, hDR₁_div⟩ :=
    sync_parallel_frame_cartan_bianchi hW_open hU_open hU_sub_W hg₁_cd hg₁_vac hE₁_cd
      (fun z hz => (hE_orth z hz).1) (fun z hz μ => (hE_col0 z hz μ).1)
      (fun z hz α a => (hE_pd0 z hz α a).1)
  obtain ⟨hγ₂_cd, hR₂_cd, hginv₂_E, hE₂_ode, hγ₂_ode, hR₂_skew, hR₂_dir, hDR₂_bianchi, hDR₂_div⟩ :=
    sync_parallel_frame_cartan_bianchi hW_open hU_open hU_sub_W hg₂_cd hg₂_vac hE₂_cd
      (fun z hz => (hE_orth z hz).2) (fun z hz μ => (hE_col0 z hz μ).2)
      (fun z hz α a => (hE_pd0 z hz α a).2)
  have hΔE_cd : ∀ α a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => syncFrameDiff4 E₁ E₂ z α a) U_box :=
    fun α a => (hE₁_cd α a).sub (hE₂_cd α a)
  have hΔγ_cd : ∀ c a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => syncRotDiff4 g₁ g₂ E₁ E₂ z c a b) U_box :=
    fun c a b => (hγ₁_cd c a b).sub (hγ₂_cd c a b)
  have hΔR_cd : ∀ a b c d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) U_box :=
    fun a b c d => (hR₁_cd a b c d).sub (hR₂_cd a b c d)
  have hj_cd : ∀ a b f : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z f) U_box := by
    intro a b f
    unfold syncMaxwellFlatCurrent4 maxwellObserverCurrent4 maxwellStress4
    refine ContDiffOn.neg (ContDiffOn.sum fun ρ _ => contDiffOn_const.mul ?_)
    refine ((contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ContDiffOn.sum fun σ _ => ?_)).sub
      (contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ContDiffOn.sum fun κ _ => ContDiffOn.sum fun σ _ => ?_)))
    · exact contDiffOn_const.mul (((hΔR_cd a b μ ν).mul (hΔR_cd a b ρ σ)).add
        ((hΔR_cd a b μ ν).mul (hΔR_cd a b ρ σ)))
    · exact ((contDiffOn_const.mul (hΔR_cd a b μ ν)).mul (hΔR_cd a b κ σ))
  have hJ_tot_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z μ) U_box := by
    intro μ
    unfold syncDiffTotalCurrent4 syncDiffOdeCurrent4 syncMaxwellPairCurrent4
      syncNormSqE4 syncNormSqRot4
    have hode_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => (∑ α : Fin 4, ∑ a : Fin 4, (syncFrameDiff4 E₁ E₂ z α a) ^ 2 +
          ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b) ^ 2) *
          syncUnitE0 μ) U_box :=
      ((ContDiffOn.sum fun α _ => ContDiffOn.sum fun a _ => (hΔE_cd α a).pow 2).add
       (ContDiffOn.sum fun c _ => ContDiffOn.sum fun a _ =>
          ContDiffOn.sum fun b _ => (hΔγ_cd c a b).pow 2)).mul contDiffOn_const
    exact hode_cd.add (contDiffOn_const.mul (ContDiffOn.sum fun a _ =>
      ContDiffOn.sum fun b _ => ContDiffOn.sum fun f _ => (hE₁_cd μ f).mul (hj_cd a b f)))
  have hunit_mink : dotProduct syncUnitE0 ((minkowskiMetric4 0).mulVec syncUnitE0) = -1 := by
    simp [syncUnitE0, minkowskiMetric4, dotProduct, Matrix.mulVec]
  have hΔR_skew : ∀ z ∈ U_box, ∀ a b c d : Fin 4,
      syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d = - syncCurvDiff4 g₁ g₂ E₁ E₂ z a b d c := by
    intro z hz a b c d
    unfold syncCurvDiff4
    rw [hR₁_skew z hz a b c d, hR₂_skew z hz a b c d]; ring
  have hj_props : ∀ z ∈ U_box, ∀ a b : Fin 4,
      IsFutureCausalRel4 minkowskiMetric4 0 syncUnitE0
        (syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z) ∧
      syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z 0 =
        (1 / 4 : ℝ) * ∑ c : Fin 4, ∑ d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2 := by
    intro z hz a b
    have hmc := maxwellObserverCurrent4_energy_and_causal hlor_mink (Set.mem_univ 0) hunit_mink
      (hΔR_skew z hz a b)
    refine ⟨hmc.1, ?_⟩
    have hlhs :
        - dotProduct
            (syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z)
            ((minkowskiMetric4 0).mulVec syncUnitE0) =
          syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z 0 := by
      simp [syncUnitE0, minkowskiMetric4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    have hGinv_mink : ∀ c c' : Fin 4,
        unitObserverInv4 minkowskiMetric4 0 syncUnitE0 c c' = if c = c' then 1 else 0 := by
      intro c c'
      unfold unitObserverInv4
      rw [Matrix.of_apply, hmink_inv]
      dsimp only [etaMat4, minkowskiMetric4, syncUnitE0]
      fin_cases c <;> fin_cases c' <;> norm_num
    have hrhs :
        (∑ c : Fin 4, ∑ c' : Fin 4, ∑ d : Fin 4, ∑ d' : Fin 4,
          unitObserverInv4 minkowskiMetric4 0 syncUnitE0 c c' *
            unitObserverInv4 minkowskiMetric4 0 syncUnitE0 d d' *
            syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d *
            syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c' d') =
        ∑ c : Fin 4, ∑ d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2 := by
      simp_rw [hGinv_mink]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single d]
        · simp [sq]
        · intro d' _ hne; have h : ¬ d = d' := Ne.symm hne; simp [h]
        · intro h; exact (h (Finset.mem_univ d)).elim
      · intro c' _ hne
        refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun d' _ => ?_
        have h : ¬ c = c' := Ne.symm hne
        simp [h]
      · intro h; exact (h (Finset.mem_univ c)).elim
    have heq := hmc.2
    change - dotProduct
      (syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z)
      ((minkowskiMetric4 0).mulVec syncUnitE0) = _ at heq
    rw [hlhs, hrhs] at heq
    exact heq
  have hJ_ab_causal_and_0 : ∀ z ∈ U_box, ∀ a b : Fin 4,
      IsFutureCausalRel4 g₁ z syncUnitE0
        (syncMaxwellPairCurrent4 E₁ (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z) ∧
      syncMaxwellPairCurrent4 E₁ (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z 0 =
        (1 / 4 : ℝ) * ∑ c : Fin 4, ∑ d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2 := by
    intro z hz a b
    obtain ⟨hj_c, hj_0⟩ := hj_props z hz a b
    have hJ_mul :
        syncMaxwellPairCurrent4 E₁ (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z =
          (E₁ z).mulVec (syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z) := rfl
    have he0_mul : (E₁ z).mulVec syncUnitE0 = syncUnitE0 := by
      ext μ
      simp [Matrix.mulVec, dotProduct, syncUnitE0, (hE_col0 z hz μ).1]
    have hbilin_E₁ : ∀ u v : Fin 4 → ℝ,
        dotProduct ((E₁ z).mulVec u) ((g₁ z).mulVec ((E₁ z).mulVec v)) =
          dotProduct u ((minkowskiMetric4 0).mulVec v) := by
      intro u v
      have h1 : dotProduct ((E₁ z).mulVec u) ((g₁ z).mulVec ((E₁ z).mulVec v)) =
          dotProduct u (((E₁ z)ᵀ * g₁ z * E₁ z).mulVec v) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_four]; ring
      rw [h1, (hE_orth z hz).1]
      rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hJ_mul, hbilin_E₁]; exact hj_c.1
    · rw [hJ_mul, ← he0_mul, hbilin_E₁]; exact hj_c.2
    · unfold syncMaxwellPairCurrent4
      simp_rw [hE₁_row0 z hz]
      simp [hj_0]
  have hJ_tot_0_eq : ∀ z ∈ U_box,
      syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 =
        syncNormSqE4 E₁ E₂ z + syncNormSqRot4 g₁ g₂ E₁ E₂ z +
        (1 / 2 : ℝ) * syncNormSqCurv4 g₁ g₂ E₁ E₂ z := by
    intro z hz
    unfold syncDiffTotalCurrent4 syncDiffOdeCurrent4 syncNormSqCurv4
    simp only [syncUnitE0, ↓reduceIte, mul_one]
    have hsum :
        (∑ a : Fin 4, ∑ b : Fin 4,
          syncMaxwellPairCurrent4 E₁ (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z 0) =
        (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2 := by
      simp_rw [fun a b => (hJ_ab_causal_and_0 z hz a b).2, ← Finset.mul_sum]
    rw [hsum]; ring
  have hJ_tot_causal : ∀ z ∈ U_box,
      IsFutureCausalRel4 g₁ z syncUnitE0 (syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z) := by
    intro z hz
    have hz_W : z ∈ W_ext := hU_sub_W hz
    have hunit1 : dotProduct syncUnitE0 ((g₁ z).mulVec syncUnitE0) = -1 := by
      simp [syncUnitE0, dotProduct, Matrix.mulVec, (hg₁_sync z hz_W).1]
    have he0_causal : IsFutureCausalRel4 g₁ z syncUnitE0 syncUnitE0 :=
      ⟨by linarith [hunit1], by linarith [hunit1]⟩
    have hode_eq : syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ z =
        (syncNormSqE4 E₁ E₂ z + syncNormSqRot4 g₁ g₂ E₁ E₂ z) • syncUnitE0 := by
      ext μ; simp [syncDiffOdeCurrent4]
    have hnn : 0 ≤ syncNormSqE4 E₁ E₂ z + syncNormSqRot4 g₁ g₂ E₁ E₂ z :=
      add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hode_c : IsFutureCausalRel4 g₁ z syncUnitE0 (syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ z) := by
      rw [hode_eq]; exact isFutureCausalRel4_smul hnn he0_causal
    have hsum_c : ∀ (s : Finset (Fin 4 × Fin 4)),
        IsFutureCausalRel4 g₁ z syncUnitE0
          (fun μ => ∑ p ∈ s,
            syncMaxwellPairCurrent4 E₁
              (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q p.1 p.2 c d) z μ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          have h0 : (fun μ : Fin 4 => ∑ p ∈ (∅ : Finset (Fin 4 × Fin 4)),
            syncMaxwellPairCurrent4 E₁
              (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q p.1 p.2 c d) z μ) = 0 := by
            ext μ; simp
          rw [h0]
          exact isFutureCausalRel4_zero g₁ z syncUnitE0
      | @insert p s hp ih =>
          have hfn : (fun μ => ∑ q ∈ insert p s,
              syncMaxwellPairCurrent4 E₁
                (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w q.1 q.2 c d) z μ) =
              syncMaxwellPairCurrent4 E₁
                (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w p.1 p.2 c d) z +
              (fun μ => ∑ q ∈ s,
                syncMaxwellPairCurrent4 E₁
                  (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w q.1 q.2 c d) z μ) := by
            ext μ; simp [Finset.sum_insert hp]
          rw [hfn]
          exact isFutureCausalRel4_add hg₁_vac.lorentzian hz_W hunit1
            (hJ_ab_causal_and_0 z hz p.1 p.2).1 ih
    have hprod_eq : (fun μ => 2 * ∑ a : Fin 4, ∑ b : Fin 4,
          syncMaxwellPairCurrent4 E₁
            (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z μ) =
        (2 : ℝ) • (fun μ => ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
          syncMaxwellPairCurrent4 E₁
            (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q p.1 p.2 c d) z μ) := by
      ext μ
      rw [Pi.smul_apply, smul_eq_mul]
      exact congrArg (2 * ·)
        (Fintype.sum_prod_type fun p : Fin 4 × Fin 4 =>
          syncMaxwellPairCurrent4 E₁
            (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q p.1 p.2 c d) z μ).symm
    have htot_eq : syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z =
        syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ z +
        (2 : ℝ) • (fun μ => ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
          syncMaxwellPairCurrent4 E₁
            (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q p.1 p.2 c d) z μ) := by
      ext μ; exact congrArg (syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ z μ + ·) (congrFun hprod_eq μ)
    rw [htot_eq]
    exact isFutureCausalRel4_add hg₁_vac.lorentzian hz_W hunit1 hode_c
      (isFutureCausalRel4_smul (by norm_num) (hsum_c Finset.univ))
  have hg_eq_of_J0 : ∀ z ∈ U_box,
      syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 = 0 → g₂ z = g₁ z := by
    intro z hz hJ0
    rw [hJ_tot_0_eq z hz] at hJ0
    have hE_nn : 0 ≤ syncNormSqE4 E₁ E₂ z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hγ_nn : 0 ≤ syncNormSqRot4 g₁ g₂ E₁ E₂ z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR_nn : 0 ≤ syncNormSqCurv4 g₁ g₂ E₁ E₂ z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hEn0 : syncNormSqE4 E₁ E₂ z = 0 := by linarith
    have hE12 : E₁ z = E₂ z := by
      ext α a
      have h1 : (syncFrameDiff4 E₁ E₂ z α a) ^ 2 ≤
          ∑ a' : Fin 4, (syncFrameDiff4 E₁ E₂ z α a') ^ 2 :=
        Finset.single_le_sum (f := fun a' => (syncFrameDiff4 E₁ E₂ z α a') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have h2 : (∑ a' : Fin 4, (syncFrameDiff4 E₁ E₂ z α a') ^ 2) ≤ syncNormSqE4 E₁ E₂ z :=
        Finset.single_le_sum (f := fun α' => ∑ a' : Fin 4, (syncFrameDiff4 E₁ E₂ z α' a') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ α)
      have hsq0 : (syncFrameDiff4 E₁ E₂ z α a) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hinv12 : (g₁ z)⁻¹ = (g₂ z)⁻¹ := by
      rw [hginv₁_E z hz, hginv₂_E z hz, hE12]
    have hm1 := (g4_mul_inv_of_lorentzian hg₁_vac.lorentzian (hU_sub_W hz)).1
    have hm2 := (g4_mul_inv_of_lorentzian hg₂_vac.lorentzian (hU_sub_W hz)).2.1
    calc g₂ z = 1 * g₂ z := (Matrix.one_mul _).symm
      _ = (g₁ z * (g₁ z)⁻¹) * g₂ z := by rw [hm1]
      _ = (g₁ z * (g₂ z)⁻¹) * g₂ z := by rw [hinv12]
      _ = g₁ z * ((g₂ z)⁻¹ * g₂ z) := Matrix.mul_assoc _ _ _
      _ = g₁ z * 1 := by rw [hm2]
      _ = g₁ z := Matrix.mul_one _
  have hJ_low0 := sync_diff_total_current_zero_low hU_open hδ_pos hE_eq_low hg_eq_low hJ_tot_0_eq
  let bgFn : SpacetimePt4 → ℝ := fun z =>
    1 +
    (∑ α : Fin 4, ∑ a : Fin 4, (|E₁ z α a| + |E₂ z α a|)) +
    (∑ μ : Fin 4, ∑ f : Fin 4, |pderivE4 μ (fun q => E₁ q μ f) z|) +
    (∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
      (|syncRotCoeff4 g₁ E₁ z c a b| + |syncRotCoeff4 g₂ E₂ z c a b|)) +
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (|syncFrameCurv4 g₁ E₁ z a b c d| + |syncFrameCurv4 g₂ E₂ z a b c d|)) +
    (∑ lam : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z|)
  have hpdE₁_cd : ∀ μ f : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 μ (fun q => E₁ q μ f)) U_box :=
    fun μ f => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hU_open (n := m) ((hE₁_cd μ f).of_le (by simp)) μ
  have hpdR₂_cd : ∀ lam a b c d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a b c d)) U_box :=
    fun lam a b c d => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hU_open (n := m) ((hR₂_cd a b c d).of_le (by simp)) lam
  have hbg_cont : ContinuousOn bgFn K_inner := by
    refine ContinuousOn.mono ?_ hKi_sub_U
    dsimp only [bgFn]
    refine ((((continuousOn_const.add
      (continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun a _ =>
        (hE₁_cd α a).continuousOn.abs.add (hE₂_cd α a).continuousOn.abs)).add
      (continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun f _ =>
        (hpdE₁_cd μ f).continuousOn.abs)).add
      (continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun b _ =>
          (hγ₁_cd c a b).continuousOn.abs.add (hγ₂_cd c a b).continuousOn.abs)).add
      (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
        continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ =>
          (hR₁_cd a b c d).continuousOn.abs.add (hR₂_cd a b c d).continuousOn.abs)).add
      (continuousOn_finsetSum _ fun lam _ => continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun c _ =>
          continuousOn_finsetSum _ fun d _ => (hpdR₂_cd lam a b c d).continuousOn.abs)
  obtain ⟨B_bg, hB_bg⟩ := hKi_comp.exists_bound_of_continuousOn hbg_cont.norm
  let M_bg : ℝ := max B_bg 1
  have hM_bg_ge1 : (1 : ℝ) ≤ M_bg := le_max_right _ _
  have hM_bg_pos : 0 < M_bg := lt_of_lt_of_le zero_lt_one hM_bg_ge1
  have hbg_le : ∀ z ∈ K_inner, bgFn z ≤ M_bg := by
    intro z hz
    have hnn : 0 ≤ bgFn z := by dsimp only [bgFn]; positivity
    have hb := hB_bg z hz
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hnn] at hb
    exact le_trans hb (le_max_left _ _)
  let C_div : ℝ := 10000000 * M_bg
  have hC_div_pos : 0 < C_div := by positivity
  refine ⟨C_div, syncDiffTotalCurrent4 g₁ g₂ E₁ E₂, hC_div_pos, hJ_tot_cd, hJ_tot_causal,
    hg_eq_of_J0, ?_, hJ_low0⟩
  intro z hz_Ki
  have hz : z ∈ U_box := hKi_sub_U hz_Ki
  have hMz : bgFn z ≤ M_bg := hbg_le z hz_Ki
  have hE₂_bd : ∀ α a : Fin 4, |E₂ z α a| ≤ M_bg := by
    intro α a
    have ha := le_trans (by linarith [abs_nonneg (E₁ z α a)])
      (Finset.single_le_sum (f := fun a' => |E₁ z α a'| + |E₂ z α a'|)
        (fun _ _ => by positivity) (Finset.mem_univ a))
    have h1 := le_trans ha (Finset.single_le_sum
      (f := fun α' => ∑ a' : Fin 4, (|E₁ z α' a'| + |E₂ z α' a'|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ α))
    have hrest : 0 ≤ (∑ μ : Fin 4, ∑ f : Fin 4, |pderivE4 μ (fun q => E₁ q μ f) z|) +
        (∑ c : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4,
          (|syncRotCoeff4 g₁ E₁ z c a' b'| + |syncRotCoeff4 g₂ E₂ z c a' b'|)) +
        (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
          (|syncFrameCurv4 g₁ E₁ z a' b' c' d'| + |syncFrameCurv4 g₂ E₂ z a' b' c' d'|)) +
        (∑ lam : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
          |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a' b' c' d') z|) := by positivity
    dsimp only [bgFn] at hMz; linarith
  have hdivE₁_bd : ∀ f : Fin 4, |∑ μ : Fin 4, pderivE4 μ (fun q => E₁ q μ f) z| ≤ M_bg := by
    intro f
    have h1 : |∑ μ : Fin 4, pderivE4 μ (fun q => E₁ q μ f) z| ≤
        ∑ μ : Fin 4, ∑ f' : Fin 4, |pderivE4 μ (fun q => E₁ q μ f') z| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun μ _ => ?_)
      exact Finset.single_le_sum (f := fun f' => |pderivE4 μ (fun q => E₁ q μ f') z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ f)
    have hrest1 : 0 ≤ (∑ α : Fin 4, ∑ a : Fin 4, (|E₁ z α a| + |E₂ z α a|)) := by positivity
    have hrest2 : 0 ≤ (∑ c : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4,
          (|syncRotCoeff4 g₁ E₁ z c a' b'| + |syncRotCoeff4 g₂ E₂ z c a' b'|)) +
        (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
          (|syncFrameCurv4 g₁ E₁ z a' b' c' d'| + |syncFrameCurv4 g₂ E₂ z a' b' c' d'|)) +
        (∑ lam : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
          |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a' b' c' d') z|) := by positivity
    dsimp only [bgFn] at hMz; linarith
  have hγ_bd : ∀ c a b : Fin 4,
      |syncRotCoeff4 g₁ E₁ z c a b| ≤ M_bg ∧ |syncRotCoeff4 g₂ E₂ z c a b| ≤ M_bg := by
    intro c a b
    have hb := Finset.single_le_sum
      (f := fun b' => |syncRotCoeff4 g₁ E₁ z c a b'| + |syncRotCoeff4 g₂ E₂ z c a b'|)
      (fun _ _ => by positivity) (Finset.mem_univ b)
    have ha := Finset.single_le_sum
      (f := fun a' => ∑ b' : Fin 4, (|syncRotCoeff4 g₁ E₁ z c a' b'| + |syncRotCoeff4 g₂ E₂ z c a' b'|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a)
    have h1 := le_trans hb (le_trans ha (Finset.single_le_sum
      (f := fun c' => ∑ a' : Fin 4, ∑ b' : Fin 4,
        (|syncRotCoeff4 g₁ E₁ z c' a' b'| + |syncRotCoeff4 g₂ E₂ z c' a' b'|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.mem_univ c)))
    have hr1 : 0 ≤ (∑ α : Fin 4, ∑ a' : Fin 4, (|E₁ z α a'| + |E₂ z α a'|)) +
        (∑ μ : Fin 4, ∑ f : Fin 4, |pderivE4 μ (fun q => E₁ q μ f) z|) := by positivity
    have hr2 : 0 ≤ (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
          (|syncFrameCurv4 g₁ E₁ z a' b' c' d'| + |syncFrameCurv4 g₂ E₂ z a' b' c' d'|)) +
        (∑ lam : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
          |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a' b' c' d') z|) := by positivity
    dsimp only [bgFn] at hMz
    exact ⟨by linarith [abs_nonneg (syncRotCoeff4 g₂ E₂ z c a b)],
           by linarith [abs_nonneg (syncRotCoeff4 g₁ E₁ z c a b)]⟩
  have hR₁_bd : ∀ a b c d : Fin 4, |syncFrameCurv4 g₁ E₁ z a b c d| ≤ M_bg := by
    intro a b c d
    have hd := Finset.single_le_sum
      (f := fun d' => |syncFrameCurv4 g₁ E₁ z a b c d'| + |syncFrameCurv4 g₂ E₂ z a b c d'|)
      (fun _ _ => by positivity) (Finset.mem_univ d)
    have hc := Finset.single_le_sum
      (f := fun c' => ∑ d' : Fin 4, (|syncFrameCurv4 g₁ E₁ z a b c' d'| + |syncFrameCurv4 g₂ E₂ z a b c' d'|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ c)
    have hb := Finset.single_le_sum
      (f := fun b' => ∑ c' : Fin 4, ∑ d' : Fin 4,
        (|syncFrameCurv4 g₁ E₁ z a b' c' d'| + |syncFrameCurv4 g₂ E₂ z a b' c' d'|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ b)
    have h1 := le_trans hd (le_trans hc (le_trans hb (Finset.single_le_sum
      (f := fun a' => ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
        (|syncFrameCurv4 g₁ E₁ z a' b' c' d'| + |syncFrameCurv4 g₂ E₂ z a' b' c' d'|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))))
    have hr1 : 0 ≤ (∑ α : Fin 4, ∑ a' : Fin 4, (|E₁ z α a'| + |E₂ z α a'|)) +
        (∑ μ : Fin 4, ∑ f : Fin 4, |pderivE4 μ (fun q => E₁ q μ f) z|) +
        (∑ c' : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4,
          (|syncRotCoeff4 g₁ E₁ z c' a' b'| + |syncRotCoeff4 g₂ E₂ z c' a' b'|)) := by positivity
    have hr2 : 0 ≤ ∑ lam : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
        |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a' b' c' d') z| := by positivity
    dsimp only [bgFn] at hMz; linarith [abs_nonneg (syncFrameCurv4 g₂ E₂ z a b c d)]
  have hdR₂_bd : ∀ lam a b c d : Fin 4,
      |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a b c d) z| ≤ M_bg := by
    intro lam a b c d
    have hd := Finset.single_le_sum
      (f := fun d' => |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a b c d') z|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ d)
    have hc := Finset.single_le_sum
      (f := fun c' => ∑ d' : Fin 4, |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a b c' d') z|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    have hb := Finset.single_le_sum
      (f := fun b' => ∑ c' : Fin 4, ∑ d' : Fin 4, |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a b' c' d') z|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    have ha := Finset.single_le_sum
      (f := fun a' => ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
        |pderivE4 lam (fun q => syncFrameCurv4 g₂ E₂ q a' b' c' d') z|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have hl := Finset.single_le_sum
      (f := fun l' => ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
        |pderivE4 l' (fun q => syncFrameCurv4 g₂ E₂ q a' b' c' d') z|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ lam)
    have h1 := le_trans hd (le_trans hc (le_trans hb (le_trans ha hl)))
    have hr1 : 0 ≤ (∑ α : Fin 4, ∑ a' : Fin 4, (|E₁ z α a'| + |E₂ z α a'|)) +
        (∑ μ : Fin 4, ∑ f : Fin 4, |pderivE4 μ (fun q => E₁ q μ f) z|) +
        (∑ c' : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4,
          (|syncRotCoeff4 g₁ E₁ z c' a' b'| + |syncRotCoeff4 g₂ E₂ z c' a' b'|)) +
        (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
          (|syncFrameCurv4 g₁ E₁ z a' b' c' d'| + |syncFrameCurv4 g₂ E₂ z a' b' c' d'|)) := by
      positivity
    dsimp only [bgFn] at hMz; linarith
  have hJ0_nn : 0 ≤ syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 := by
    rw [hJ_tot_0_eq z hz]
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hcomp_sq_le :
      (∀ α a : Fin 4, (syncFrameDiff4 E₁ E₂ z α a) ^ 2 ≤ 2 * syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0) ∧
      (∀ c a b : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b) ^ 2 ≤ 2 * syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0) ∧
      (∀ a b c d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2 ≤ 2 * syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0) := by
    have hEq := hJ_tot_0_eq z hz
    have hEnn : 0 ≤ syncNormSqE4 E₁ E₂ z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hγnn : 0 ≤ syncNormSqRot4 g₁ g₂ E₁ E₂ z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hRnn : 0 ≤ syncNormSqCurv4 g₁ g₂ E₁ E₂ z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨fun α a => ?_, fun c a b => ?_, fun a b c d => ?_⟩
    · have h1 := Finset.single_le_sum (f := fun a' => (syncFrameDiff4 E₁ E₂ z α a') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have h2 := Finset.single_le_sum (f := fun α' => ∑ a' : Fin 4, (syncFrameDiff4 E₁ E₂ z α' a') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ α)
      have hle : (syncFrameDiff4 E₁ E₂ z α a) ^ 2 ≤ syncNormSqE4 E₁ E₂ z := le_trans h1 h2
      linarith
    · have h1 := Finset.single_le_sum (f := fun b' => (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have h2 := Finset.single_le_sum (f := fun a' => ∑ b' : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z c a' b') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have h3 := Finset.single_le_sum (f := fun c' => ∑ a' : Fin 4, ∑ b' : Fin 4, (syncRotDiff4 g₁ g₂ E₁ E₂ z c' a' b') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)
      have hle : (syncRotDiff4 g₁ g₂ E₁ E₂ z c a b) ^ 2 ≤ syncNormSqRot4 g₁ g₂ E₁ E₂ z :=
        le_trans h1 (le_trans h2 h3)
      linarith
    · have h1 := Finset.single_le_sum (f := fun d' => (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ d)
      have h2 := Finset.single_le_sum (f := fun c' => ∑ d' : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c' d') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)
      have h3 := Finset.single_le_sum (f := fun b' => ∑ c' : Fin 4, ∑ d' : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b' c' d') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have h4 := Finset.single_le_sum
        (f := fun a' => ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a' b' c' d') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have hle : (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2 ≤ syncNormSqCurv4 g₁ g₂ E₁ E₂ z :=
        le_trans h1 (le_trans h2 (le_trans h3 h4))
      linarith
  obtain ⟨hJ_ode_diff, hJ_ode_div⟩ := sync_diff_ode_current_div_bound hU_open hz hM_bg_ge1 hJ0_nn
    hE₁_cd hE₂_cd hγ₁_cd hγ₂_cd (hE₁_ode z hz) (hE₂_ode z hz) (hγ₁_ode z hz) (hγ₂_ode z hz)
    hE₂_bd hγ_bd hcomp_sq_le.1 hcomp_sq_le.2.1 hcomp_sq_le.2.2
  have hj_zero_le : ∀ a b : Fin 4,
      syncMaxwellFlatCurrent4 (fun q c d => syncCurvDiff4 g₁ g₂ E₁ E₂ q a b c d) z 0 ≤
        syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 := by
    intro a b
    rw [(hj_props z hz a b).2, hJ_tot_0_eq z hz]
    have hEnn : 0 ≤ syncNormSqE4 E₁ E₂ z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hγnn : 0 ≤ syncNormSqRot4 g₁ g₂ E₁ E₂ z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsub_nn : 0 ≤ ∑ c : Fin 4, ∑ d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsub_R : (∑ c : Fin 4, ∑ d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b c d) ^ 2) ≤
        syncNormSqCurv4 g₁ g₂ E₁ E₂ z := by
      have hb' := Finset.single_le_sum
        (f := fun b' => ∑ c : Fin 4, ∑ d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a b' c d) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ b)
      have ha' := Finset.single_le_sum
        (f := fun a' => ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (syncCurvDiff4 g₁ g₂ E₁ E₂ z a' b' c d) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      exact le_trans hb' ha'
    linarith only [hEnn, hγnn, hsub_nn, hsub_R]
  have hJ_ab_div_and_diff : ∀ a b : Fin 4,
      (∀ μ : Fin 4, DifferentiableAt ℝ
        (fun q => syncMaxwellPairCurrent4 E₁
          (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z) ∧
      |∑ μ : Fin 4, pderivE4 μ
        (fun q => syncMaxwellPairCurrent4 E₁
          (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z| ≤
      100000 * M_bg * syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 :=
    fun a b => sync_maxwell_pair_div_bound hU_open hz hM_bg_pos hJ0_nn
      hR₁_cd hR₂_cd hE₁_cd hΔR_skew
      (hR₁_dir z hz) (hR₂_dir z hz)
      (hDR₁_bianchi z hz) (hDR₂_bianchi z hz)
      (hDR₁_div z hz) (hDR₂_div z hz)
      (fun a' b' => (hj_props z hz a' b').1) hj_zero_le
      hdivE₁_bd hγ_bd hR₁_bd hdR₂_bd
      hcomp_sq_le.1 hcomp_sq_le.2.1 hcomp_sq_le.2.2 a b
  have hdiv_tot_split :
      (∑ μ : Fin 4, pderivE4 μ (fun q => syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ q μ) z) =
      (∑ μ : Fin 4, pderivE4 μ (fun q => syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ q μ) z) +
      2 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, pderivE4 μ
        (fun q => syncMaxwellPairCurrent4 E₁
          (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z :=
    sync_total_current_div_split
      (J_ode := syncDiffOdeCurrent4 g₁ g₂ E₁ E₂)
      (J_pair := fun a b => syncMaxwellPairCurrent4 E₁
        (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d))
      hJ_ode_diff (fun a b μ => (hJ_ab_div_and_diff a b).1 μ)
  rw [hdiv_tot_split]
  have hsum_ab_bd :
      |2 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, pderivE4 μ
        (fun q => syncMaxwellPairCurrent4 E₁
          (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z| ≤
      3200000 * M_bg * syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 := by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have h1 :
        |∑ a : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, pderivE4 μ
          (fun q => syncMaxwellPairCurrent4 E₁
            (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z| ≤
        1600000 * M_bg * syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 := by
      calc |∑ a : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, pderivE4 μ
              (fun q => syncMaxwellPairCurrent4 E₁
                (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z|
          ≤ ∑ a : Fin 4, ∑ b : Fin 4,
              |∑ μ : Fin 4, pderivE4 μ
                (fun q => syncMaxwellPairCurrent4 E₁
                  (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, (100000 * M_bg * syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (hJ_ab_div_and_diff a b).2
        _ = 1600000 * M_bg * syncDiffTotalCurrent4 g₁ g₂ E₁ E₂ z 0 := by simp; ring
    linarith
  have htot_tri := abs_add_le
    (∑ μ : Fin 4, pderivE4 μ (fun q => syncDiffOdeCurrent4 g₁ g₂ E₁ E₂ q μ) z)
    (2 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, pderivE4 μ
      (fun q => syncMaxwellPairCurrent4 E₁
        (fun w c d => syncCurvDiff4 g₁ g₂ E₁ E₂ w a b c d) q μ) z)
  dsimp only [C_div]
  nlinarith [htot_tri, hJ_ode_div, hsum_ab_bd, hM_bg_pos, hJ0_nn]

private lemma sec3_coord_and_spatial_le_norm (p q : SpacetimePt4) :
    |p 0 - q 0| ≤ ‖p - q‖ ∧ ‖spatialPart4 p - spatialPart4 q‖ ≤ ‖p - q‖ ∧
    ∀ i : Fin 3, |(spatialPart4 p - spatialPart4 q) i| ≤ ‖spatialPart4 p - spatialPart4 q‖ := by
  have h0 : |p 0 - q 0| ≤ ‖p - q‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) 0
  have hsp : ‖spatialPart4 p - spatialPart4 q‖ ≤ ‖p - q‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_four]
    have h1 : (spatialPart4 p - spatialPart4 q) 0 = (p - q) 1 := rfl
    have h2 : (spatialPart4 p - spatialPart4 q) 1 = (p - q) 2 := rfl
    have h3 : (spatialPart4 p - spatialPart4 q) 2 = (p - q) 3 := rfl
    rw [h1, h2, h3]
    nlinarith [sq_nonneg ‖(p - q) 0‖]
  refine ⟨h0, hsp, fun i => ?_⟩
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (spatialPart4 p - spatialPart4 q) i

private def mkVec3 (x0 x1 x2 : ℝ) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x0, x1, x2]

private def mkBoxPt4 (u x0 x1 x2 : ℝ) : SpacetimePt4 :=
  mkSpacetimePt4 u (mkVec3 x0 x1 x2)

private lemma mkBoxPt4_cont :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => mkBoxPt4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let L : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] SpacetimePt4 :=
    { toFun := fun p => mkBoxPt4 p.1 p.2.1 p.2.2.1 p.2.2.2
      map_add' := fun p q => by
        ext μ; fin_cases μ <;> simp [mkBoxPt4, mkSpacetimePt4, mkVec3]
      map_smul' := fun c p => by
        ext μ; fin_cases μ <;> simp [mkBoxPt4, mkSpacetimePt4, mkVec3] }
  exact L.toContinuousLinearMap.continuous

private lemma mkBoxPt4_hasDerivAt_coords (f : SpacetimePt4 → ℝ)
    (u x0 x1 x2 : ℝ) (hf : DifferentiableAt ℝ f (mkBoxPt4 u x0 x1 x2)) :
    HasDerivAt (fun s => f (mkBoxPt4 s x0 x1 x2))
      (pderivE4 0 f (mkBoxPt4 u x0 x1 x2)) u ∧
    HasDerivAt (fun s => f (mkBoxPt4 u s x1 x2))
      (pderivE4 (spatialIdx4 0) f (mkBoxPt4 u x0 x1 x2)) x0 ∧
    HasDerivAt (fun s => f (mkBoxPt4 u x0 s x2))
      (pderivE4 (spatialIdx4 1) f (mkBoxPt4 u x0 x1 x2)) x1 ∧
    HasDerivAt (fun s => f (mkBoxPt4 u x0 x1 s))
      (pderivE4 (spatialIdx4 2) f (mkBoxPt4 u x0 x1 x2)) x2 := by
  let z := mkBoxPt4 u x0 x1 x2
  have hlin : ∀ (a : ℝ) (μ : Fin 4),
      HasDerivAt (fun s : ℝ => z + (s - a) • basisE4 μ) (basisE4 μ) a := by
    intro a μ
    have h1 := (((hasDerivAt_id a).sub_const a).smul_const (basisE4 μ)).const_add z
    rwa [one_smul] at h1
  have hd0 : HasDerivAt (fun s : ℝ => mkBoxPt4 s x0 x1 x2) (basisE4 0) u := by
    have heq : (fun s : ℝ => mkBoxPt4 s x0 x1 x2) = fun s => z + (s - u) • basisE4 0 := by
      funext s; ext μ; fin_cases μ <;> simp [z, mkBoxPt4, mkSpacetimePt4, mkVec3, basisE4]
    rw [heq]; exact hlin u 0
  have hd1 : HasDerivAt (fun s : ℝ => mkBoxPt4 u s x1 x2) (basisE4 (spatialIdx4 0)) x0 := by
    have heq : (fun s : ℝ => mkBoxPt4 u s x1 x2) =
        fun s => z + (s - x0) • basisE4 (spatialIdx4 0) := by
      funext s; ext μ; fin_cases μ <;>
        simp [z, mkBoxPt4, mkSpacetimePt4, mkVec3, basisE4, spatialIdx4]
    rw [heq]; exact hlin x0 (spatialIdx4 0)
  have hd2 : HasDerivAt (fun s : ℝ => mkBoxPt4 u x0 s x2) (basisE4 (spatialIdx4 1)) x1 := by
    have heq : (fun s : ℝ => mkBoxPt4 u x0 s x2) =
        fun s => z + (s - x1) • basisE4 (spatialIdx4 1) := by
      funext s; ext μ; fin_cases μ <;>
        simp [z, mkBoxPt4, mkSpacetimePt4, mkVec3, basisE4, spatialIdx4]
    rw [heq]; exact hlin x1 (spatialIdx4 1)
  have hd3 : HasDerivAt (fun s : ℝ => mkBoxPt4 u x0 x1 s) (basisE4 (spatialIdx4 2)) x2 := by
    have heq : (fun s : ℝ => mkBoxPt4 u x0 x1 s) =
        fun s => z + (s - x2) • basisE4 (spatialIdx4 2) := by
      funext s; ext μ; fin_cases μ <;>
        simp [z, mkBoxPt4, mkSpacetimePt4, mkVec3, basisE4, spatialIdx4]
    rw [heq]; exact hlin x2 (spatialIdx4 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pderivE4; exact hf.hasFDerivAt.comp_hasDerivAt u hd0
  · unfold pderivE4; exact hf.hasFDerivAt.comp_hasDerivAt x0 hd1
  · unfold pderivE4; exact hf.hasFDerivAt.comp_hasDerivAt x1 hd2
  · unfold pderivE4; exact hf.hasFDerivAt.comp_hasDerivAt x2 hd3

/-- Uniform spatial-block Lipschitz bound on `Metric.closedBall z_b (δ_W / 4) ⊆ K_inner`
for all `z_b ∈ K_mid`. -/
private lemma exists_spatial_block_lip_on_K_mid
    {W_ext U_box K_inner K_mid : Set SpacetimePt4} {δ_W : ℝ}
    (hU_open : IsOpen U_box) (hKi_comp : IsCompact K_inner)
    (hKi_sub_U : K_inner ⊆ U_box) (hU_sub_W : U_box ⊆ W_ext)
    (hKmid_ball : ∀ z ∈ K_mid, ∀ w : SpacetimePt4,
      |w 0 - z 0| ≤ δ_W / 4 → ‖spatialPart4 w - spatialPart4 z‖ ≤ δ_W / 4 → w ∈ K_inner)
    {g₁ : Sym2Field4}
    (hg₁_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₁ z μ ν) W_ext) :
    ∃ M_dg : ℝ, 0 ≤ M_dg ∧
      ∀ z_b ∈ K_mid,
        Metric.closedBall z_b (δ_W / 4) ⊆ K_inner ∧
        ∀ w₁ ∈ Metric.closedBall z_b (δ_W / 4), ∀ w₂ ∈ Metric.closedBall z_b (δ_W / 4),
          ∀ i j : Fin 3,
            |admSpatialBlock4 g₁ w₁ i j - admSpatialBlock4 g₁ w₂ i j| ≤ M_dg * ‖w₁ - w₂‖ := by
  have hball_sub : ∀ z_b ∈ K_mid, Metric.closedBall z_b (δ_W / 4) ⊆ K_inner := by
    intro z_b hzb w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    obtain ⟨h0, hsp, _⟩ := sec3_coord_and_spatial_le_norm w z_b
    exact hKmid_ball z_b hzb w (le_trans h0 hw) (le_trans hsp hw)
  have hfderiv_cont : ∀ i j : Fin 3,
      ContinuousOn (fun z => ‖fderiv ℝ (fun q => admSpatialBlock4 g₁ q i j) z‖) K_inner := by
    intro i j
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => admSpatialBlock4 g₁ q i j) U_box :=
      (hg₁_cd (spatialIdx4 i) (spatialIdx4 j)).mono hU_sub_W
    have hfd : ContinuousOn (fderiv ℝ (fun q => admSpatialBlock4 g₁ q i j)) U_box := by
      have hfd_w := hcd.continuousOn_fderivWithin hU_open.uniqueDiffOn (by simp)
      intro z hz
      have heq : ∀ᶠ q in nhds z,
          fderivWithin ℝ (fun w => admSpatialBlock4 g₁ w i j) U_box q =
            fderiv ℝ (fun w => admSpatialBlock4 g₁ w i j) q := by
        filter_upwards [hU_open.mem_nhds hz] with q hq
        exact fderivWithin_of_isOpen hU_open hq
      exact ((hfd_w z hz).continuousAt (hU_open.mem_nhds hz)).congr heq |>.continuousWithinAt
    exact (hfd.mono hKi_sub_U).norm
  have hsum_cont : ContinuousOn
      (fun z => ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fun q => admSpatialBlock4 g₁ q i j) z‖)
      K_inner :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hfderiv_cont i j
  obtain ⟨B, hB⟩ := hKi_comp.exists_bound_of_continuousOn hsum_cont
  let M_dg : ℝ := max B 0
  refine ⟨M_dg, le_max_right _ _, fun z_b hzb => ⟨hball_sub z_b hzb, ?_⟩⟩
  intro w₁ hw₁ w₂ hw₂ i j
  have hconv : Convex ℝ (Metric.closedBall z_b (δ_W / 4)) := convex_closedBall z_b (δ_W / 4)
  have hbd_on : ∀ q ∈ Metric.closedBall z_b (δ_W / 4),
      ‖fderiv ℝ (fun w => admSpatialBlock4 g₁ w i j) q‖ ≤ M_dg := by
    intro q hq
    have hq_Ki : q ∈ K_inner := hball_sub z_b hzb hq
    have h1 : ‖fderiv ℝ (fun w => admSpatialBlock4 g₁ w i j) q‖ ≤
        ∑ i' : Fin 3, ∑ j' : Fin 3, ‖fderiv ℝ (fun w => admSpatialBlock4 g₁ w i' j') q‖ :=
      le_trans
        (Finset.single_le_sum (f := fun j' => ‖fderiv ℝ (fun w => admSpatialBlock4 g₁ w i j') q‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum
          (f := fun i' => ∑ j' : Fin 3, ‖fderiv ℝ (fun w => admSpatialBlock4 g₁ w i' j') q‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    have hsum_nn : 0 ≤ ∑ i' : Fin 3, ∑ j' : Fin 3,
        ‖fderiv ℝ (fun w => admSpatialBlock4 g₁ w i' j') q‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hb := hB q hq_Ki
    rw [Real.norm_of_nonneg hsum_nn] at hb
    exact le_trans h1 (le_trans hb (le_max_left _ _))
  have hdiff_all : ∀ q ∈ Metric.closedBall z_b (δ_W / 4),
      DifferentiableAt ℝ (fun w => admSpatialBlock4 g₁ w i j) q := fun q hq =>
    (((hg₁_cd (spatialIdx4 i) (spatialIdx4 j)).mono hU_sub_W).contDiffAt
      (hU_open.mem_nhds (hKi_sub_U (hball_sub z_b hzb hq)))).differentiableAt (by simp)
  simpa [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_fderiv_le hdiff_all hbd_on hw₂ hw₁

private def frozenConeRadius (u_b δ η u : ℝ) : ℝ :=
  (1 + η / 2) * (u_b - u) + (η / 2) * δ

private def frozenConeQuad (H_b : Matrix (Fin 3) (Fin 3) ℝ) (x_b x : Vec3) : ℝ :=
  dotProduct (fun i => (x - x_b) i) (H_b.mulVec (fun i => (x - x_b) i))

private def frozenConeCutoff (H_b : Matrix (Fin 3) (Fin 3) ℝ) (u_b δ η κ : ℝ)
    (x_b : Vec3) (z : SpacetimePt4) : ℝ :=
  Real.smoothTransition
    (((frozenConeRadius u_b δ η (z 0)) ^ 2 - frozenConeQuad H_b x_b (spatialPart4 z)) / κ)

private lemma frozenConeCutoff_props (H_b : Matrix (Fin 3) (Fin 3) ℝ) (hH_sym : H_b.IsSymm)
    (u_b δ η κ : ℝ) (x_b : Vec3) :
    ContDiff ℝ (⊤ : ℕ∞) (frozenConeCutoff H_b u_b δ η κ x_b) ∧
    (∀ z : SpacetimePt4, 0 ≤ frozenConeCutoff H_b u_b δ η κ x_b z ∧
      frozenConeCutoff H_b u_b δ η κ x_b z ≤ 1) ∧
    (0 < κ → ∀ z : SpacetimePt4,
      (frozenConeRadius u_b δ η (z 0)) ^ 2 ≤ frozenConeQuad H_b x_b (spatialPart4 z) →
        frozenConeCutoff H_b u_b δ η κ x_b z = 0) ∧
    (0 < κ → ∀ z : SpacetimePt4,
      κ ≤ (frozenConeRadius u_b δ η (z 0)) ^ 2 - frozenConeQuad H_b x_b (spatialPart4 z) →
        frozenConeCutoff H_b u_b δ η κ x_b z = 1) ∧
    (∀ z : SpacetimePt4,
      let Φ_z := ((frozenConeRadius u_b δ η (z 0)) ^ 2 -
        frozenConeQuad H_b x_b (spatialPart4 z)) / κ
      let c_z := (2 * deriv Real.smoothTransition Φ_z) / κ
      pderivE4 0 (frozenConeCutoff H_b u_b δ η κ x_b) z =
        - (c_z * ((1 + η / 2) * frozenConeRadius u_b δ η (z 0))) ∧
      ∀ i : Fin 3,
        pderivE4 (spatialIdx4 i) (frozenConeCutoff H_b u_b δ η κ x_b) z =
          - (c_z * (H_b.mulVec (fun j => (spatialPart4 z - x_b) j)) i)) := by
  let Φ_fn : SpacetimePt4 → ℝ := fun z =>
    ((frozenConeRadius u_b δ η (z 0)) ^ 2 - frozenConeQuad H_b x_b (spatialPart4 z)) / κ
  have hsp_clm : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (spatialPart4 z - x_b) i) :=
    fun i => (coordCLM4 (spatialIdx4 i)).contDiff.sub contDiff_const
  have hR_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => frozenConeRadius u_b δ η (z 0)) :=
    (contDiff_const.mul (contDiff_const.sub (coordCLM4 0).contDiff)).add contDiff_const
  have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => frozenConeQuad H_b x_b (spatialPart4 z)) := by
    unfold frozenConeQuad
    simp only [dotProduct, Matrix.mulVec]
    exact ContDiff.sum fun i _ => (hsp_clm i).mul
      (ContDiff.sum fun j _ => contDiff_const.mul (hsp_clm j))
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ_fn := (hR_cd.pow 2 |>.sub hQ_cd).div_const κ
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) (frozenConeCutoff H_b u_b δ η κ x_b) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp hΦ_cd
  refine ⟨hχ_cd, fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun hκ z hle => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le),
    fun hκ z hge => Real.smoothTransition.one_of_one_le ((le_div_iff₀ hκ).mpr (by linarith)),
    fun z => ?_⟩
  intro Φ_z c_z
  have hline : ∀ (μ : Fin 4),
      pderivE4 μ (frozenConeCutoff H_b u_b δ η κ x_b) z =
        deriv Real.smoothTransition Φ_z *
          deriv (fun t : ℝ => Φ_fn (z + t • basisE4 μ)) 0 := by
    intro μ
    have hγ : HasDerivAt (fun t : ℝ => z + t • basisE4 μ) (basisE4 μ) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisE4 μ)).const_add z
      rwa [one_smul] at h1
    have hz0 : z + (0 : ℝ) • basisE4 μ = z := by simp
    have hΦd : HasDerivAt (fun t : ℝ => Φ_fn (z + t • basisE4 μ))
        (fderiv ℝ Φ_fn z (basisE4 μ)) 0 := by
      have hf : HasFDerivAt Φ_fn (fderiv ℝ Φ_fn z) (z + (0 : ℝ) • basisE4 μ) := by
        rw [hz0]; exact (hΦ_cd.differentiable (by simp) z).hasFDerivAt
      exact hf.comp_hasDerivAt 0 hγ
    have hstd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition Φ_z)
        (Φ_fn (z + (0 : ℝ) • basisE4 μ)) := by
      rw [hz0]
      exact ((Real.smoothTransition.contDiff :
        ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).differentiable (by simp) Φ_z).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => frozenConeCutoff H_b u_b δ η κ x_b (z + t • basisE4 μ))
        (deriv Real.smoothTransition Φ_z * fderiv ℝ Φ_fn z (basisE4 μ)) 0 :=
      hstd.comp 0 hΦd
    have hχd : HasDerivAt (fun t : ℝ => frozenConeCutoff H_b u_b δ η κ x_b (z + t • basisE4 μ))
        (pderivE4 μ (frozenConeCutoff H_b u_b δ η κ x_b) z) 0 := by
      unfold pderivE4
      have hf : HasFDerivAt (frozenConeCutoff H_b u_b δ η κ x_b)
          (fderiv ℝ (frozenConeCutoff H_b u_b δ η κ x_b) z) (z + (0 : ℝ) • basisE4 μ) := by
        rw [hz0]; exact (hχ_cd.differentiable (by simp) z).hasFDerivAt
      exact hf.comp_hasDerivAt 0 hγ
    rw [hχd.unique hcomp, hΦd.deriv]
  refine ⟨?_, fun i => ?_⟩
  · rw [hline 0]
    have hfn0 : (fun t : ℝ => Φ_fn (z + t • basisE4 0)) =
        fun t : ℝ => (((frozenConeRadius u_b δ η (z 0 + t)) ^ 2 -
          frozenConeQuad H_b x_b (spatialPart4 z)) / κ) := by
      funext t
      have hsp_eq : spatialPart4 (z + t • basisE4 0) = spatialPart4 z := by
        ext j; fin_cases j <;> simp [spatialPart4, basisE4]
      have h0_eq : (z + t • basisE4 0) 0 = z 0 + t := by simp [basisE4]
      simp [Φ_fn, hsp_eq, h0_eq]
    rw [hfn0]
    have hdR : HasDerivAt (fun t : ℝ => frozenConeRadius u_b δ η (z 0 + t)) (- (1 + η / 2)) 0 := by
      unfold frozenConeRadius
      have h1 : HasDerivAt (fun t : ℝ => u_b - (z 0 + t)) (-1) 0 := by
        have h1a := (hasDerivAt_const (0 : ℝ) u_b).fun_sub ((hasDerivAt_id (0 : ℝ)).const_add (z 0))
        simpa using h1a
      have h2 := (h1.const_mul (1 + η / 2)).add_const ((η / 2) * δ)
      convert h2 using 1; ring
    have hdΦ : HasDerivAt (fun t : ℝ => (((frozenConeRadius u_b δ η (z 0 + t)) ^ 2 -
          frozenConeQuad H_b x_b (spatialPart4 z)) / κ))
        ((2 * (frozenConeRadius u_b δ η (z 0)) * (- (1 + η / 2))) / κ) 0 := by
      have hsq : HasDerivAt (fun t : ℝ => (frozenConeRadius u_b δ η (z 0 + t)) ^ 2)
          (2 * frozenConeRadius u_b δ η (z 0) * (- (1 + η / 2))) 0 := by
        have hm := hdR.fun_mul hdR
        convert hm using 1
        · funext t; exact sq _
        · simp; ring
      simpa using (hsq.sub_const (frozenConeQuad H_b x_b (spatialPart4 z))).div_const κ
    rw [hdΦ.deriv]
    dsimp only [c_z]; ring
  · rw [hline (spatialIdx4 i)]
    let v : Fin 3 → ℝ := fun j => (spatialPart4 z - x_b) j
    let e_i : Fin 3 → ℝ := fun j => if j = i then 1 else 0
    have hfn_i : (fun t : ℝ => Φ_fn (z + t • basisE4 (spatialIdx4 i))) =
        fun t : ℝ => (((frozenConeRadius u_b δ η (z 0)) ^ 2 -
          (frozenConeQuad H_b x_b (spatialPart4 z) +
            t * (2 * (H_b.mulVec v) i) + t ^ 2 * H_b i i)) / κ) := by
      funext t
      have h0_eq : (z + t • basisE4 (spatialIdx4 i)) 0 = z 0 := by
        fin_cases i <;> simp [spatialIdx4, basisE4]
      have hsp_eq : ∀ j : Fin 3,
          (spatialPart4 (z + t • basisE4 (spatialIdx4 i)) - x_b) j = v j + t * e_i j := by
        intro j
        fin_cases i <;> fin_cases j <;>
          simp [v, e_i, spatialPart4, spatialIdx4, basisE4] <;> ring
      have hQ_eq : frozenConeQuad H_b x_b (spatialPart4 (z + t • basisE4 (spatialIdx4 i))) =
          frozenConeQuad H_b x_b (spatialPart4 z) +
            t * (2 * (H_b.mulVec v) i) + t ^ 2 * H_b i i := by
        have hv0 : (spatialPart4 z - x_b) 0 = v 0 := rfl
        have hv1 : (spatialPart4 z - x_b) 1 = v 1 := rfl
        have hv2 : (spatialPart4 z - x_b) 2 = v 2 := rfl
        unfold frozenConeQuad
        simp only [hsp_eq, hv0, hv1, hv2, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        have h01 : H_b 0 1 = H_b 1 0 := congrFun (congrFun hH_sym.eq 1) 0
        have h02 : H_b 0 2 = H_b 2 0 := congrFun (congrFun hH_sym.eq 2) 0
        have h12 : H_b 1 2 = H_b 2 1 := congrFun (congrFun hH_sym.eq 2) 1
        fin_cases i <;> simp [e_i, h01, h02, h12] <;> ring
      simp [Φ_fn, h0_eq, hQ_eq]
    rw [hfn_i]
    have hdQ : HasDerivAt (fun t : ℝ => frozenConeQuad H_b x_b (spatialPart4 z) +
          t * (2 * (H_b.mulVec v) i) + t ^ 2 * H_b i i)
        (2 * (H_b.mulVec v) i) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t * (2 * (H_b.mulVec v) i)) (2 * (H_b.mulVec v) i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (2 * (H_b.mulVec v) i)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * H_b i i) 0 0 := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ)) 0 := by
          have hm := (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
          simpa [sq] using hm
        simpa using hsq.mul_const (H_b i i)
      have hsum := ((hasDerivAt_const (0 : ℝ)
        (frozenConeQuad H_b x_b (spatialPart4 z))).fun_add h1).fun_add h2
      simpa using hsum
    have hdΦ : HasDerivAt (fun t : ℝ => (((frozenConeRadius u_b δ η (z 0)) ^ 2 -
          (frozenConeQuad H_b x_b (spatialPart4 z) +
            t * (2 * (H_b.mulVec v) i) + t ^ 2 * H_b i i)) / κ))
        ((- (2 * (H_b.mulVec v) i)) / κ) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) ((frozenConeRadius u_b δ η (z 0)) ^ 2)).fun_sub hdQ).div_const κ
    rw [hdΦ.deriv]
    dsimp only [c_z, v]; ring

/-- Nonnegative flux pairing `0 ≤ ∑ μ, (- ∂_μ χ)(z) J^μ(z)` of the frozen-cone cutoff `χ` with
any future-causal vector field `J` on the integration box around `z_b ∈ K_mid`. -/
private lemma frozen_cone_grad_pairing_nonneg
    {W_ext U_box : Set SpacetimePt4} {δ_W M_dg : ℝ}
    (hKi_sub_U : ∀ {z : SpacetimePt4}, z ∈ U_box → z ∈ W_ext)
    (hM_dg_nn : 0 ≤ M_dg)
    {g₁ : Sym2Field4}
    (hg₁_lor : IsLorentzianMetric4 g₁ W_ext)
    (hg₁_sync : ∀ z ∈ W_ext, g₁ z 0 0 = -1 ∧
      ∀ i : Fin 3, g₁ z 0 (spatialIdx4 i) = 0 ∧ g₁ z (spatialIdx4 i) 0 = 0)
    (hg₁_near : ∀ z ∈ W_ext, matL1Norm4 (g₁ z - etaMat4) ≤ 1 / 100)
    {z_b : SpacetimePt4} (hzb_U : z_b ∈ U_box)
    (hlip_zb : ∀ w₁ ∈ Metric.closedBall z_b (δ_W / 4), ∀ w₂ ∈ Metric.closedBall z_b (δ_W / 4),
      ∀ i j : Fin 3,
        |admSpatialBlock4 g₁ w₁ i j - admSpatialBlock4 g₁ w₂ i j| ≤ M_dg * ‖w₁ - w₂‖)
    {δ η κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ δ_W / 16)
    (hη_lo : 100 * (M_dg + 1) * δ ≤ η) (hη_hi : η ≤ 1 / 4) (hκ_pos : 0 < κ)
    {J : SpacetimePt4 → Fin 4 → ℝ}
    (hJ_causal : ∀ z ∈ U_box, IsFutureCausalRel4 g₁ z syncUnitE0 (J z))
    {z : SpacetimePt4} (hz_U : z ∈ U_box)
    (hu_mem : z 0 ∈ Icc (z_b 0 - δ) (z_b 0)) :
    0 ≤ ∑ μ : Fin 4,
      (- pderivE4 μ (frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b)) z) *
        J z μ := by
  let H_b := admSpatialBlock4 g₁ z_b
  let u_b := z_b 0
  let x_b := spatialPart4 z_b
  let χ := frozenConeCutoff H_b u_b δ η κ x_b
  have hzb_W : z_b ∈ W_ext := hKi_sub_U hzb_U
  have hz_W : z ∈ W_ext := hKi_sub_U hz_U
  have hHb_sym : H_b.IsSymm := by
    ext i j
    exact congrFun (congrFun (hg₁_lor.symm z_b hzb_W).eq (spatialIdx4 i)) (spatialIdx4 j)
  obtain ⟨_, _, _, _, hpd_χ⟩ := frozenConeCutoff_props H_b hHb_sym u_b δ η κ x_b
  obtain ⟨hpd0, hpdi⟩ := hpd_χ z
  let Φ_z := ((frozenConeRadius u_b δ η (z 0)) ^ 2 - frozenConeQuad H_b x_b (spatialPart4 z)) / κ
  let c_z := (2 * deriv Real.smoothTransition Φ_z) / κ
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  have hR_bounds :
      (η / 2) * δ ≤ frozenConeRadius u_b δ η (z 0) ∧
      frozenConeRadius u_b δ η (z 0) ≤ (5 / 4) * δ := by
    unfold frozenConeRadius
    have hu1 : 0 ≤ u_b - z 0 := by linarith [hu_mem.2]
    have hu2 : u_b - z 0 ≤ δ := by linarith [hu_mem.1]
    constructor
    · nlinarith
    · nlinarith
  have hR_pos : 0 < frozenConeRadius u_b δ η (z 0) :=
    lt_of_lt_of_le (by positivity) hR_bounds.1
  by_cases hcone : frozenConeQuad H_b x_b (spatialPart4 z) ≤ (frozenConeRadius u_b δ η (z 0)) ^ 2
  · -- Inside or on the frozen cone: `- dχ(z) = c_z • ω_cone` with `c_z ≥ 0` and `ω_cone` future-causal!
    have hcz_nn : 0 ≤ c_z :=
      div_nonneg (mul_nonneg (by norm_num) Real.smoothTransition.monotone.deriv_nonneg) hκ_pos.le
    let v : Vec3 := spatialPart4 z - x_b
    let v3 : Fin 3 → ℝ := fun i => v i
    have hnear_b := sync_near_mink_spatial_bounds (hg₁_sync z_b hzb_W) (hg₁_near z_b hzb_W)
    have hnear_z := sync_near_mink_spatial_bounds (hg₁_sync z hz_W) (hg₁_near z hz_W)
    have hv_sq_R : ‖v‖ ^ 2 ≤ 2 * (frozenConeRadius u_b δ η (z 0)) ^ 2 := by
      have hqb := (hnear_b.2.1 v).1
      change (99 / 100 : ℝ) * ‖v‖ ^ 2 ≤ frozenConeQuad H_b x_b (spatialPart4 z) at hqb
      nlinarith
    have hv_le_2δ : ‖v‖ ≤ 2 * δ := by
      have hqb := (hnear_b.2.1 v).1
      change (99 / 100 : ℝ) * ‖v‖ ^ 2 ≤ frozenConeQuad H_b x_b (spatialPart4 z) at hqb
      have hR_sq : (frozenConeRadius u_b δ η (z 0)) ^ 2 ≤ ((5 / 4) * δ) ^ 2 :=
        (sq_le_sq₀ hR_pos.le (by positivity)).mpr hR_bounds.2
      have hsq : ‖v‖ ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hzzb_le_3δ : ‖z - z_b‖ ≤ 3 * δ := by
      have hsq : ‖z - z_b‖ ^ 2 = (z 0 - u_b) ^ 2 + ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_three]
        have h0 : (z - z_b) 0 = z 0 - u_b := rfl
        have h1 : (z - z_b) 1 = v 0 := rfl
        have h2 : (z - z_b) 2 = v 1 := rfl
        have h3 : (z - z_b) 3 = v 2 := rfl
        rw [h0, h1, h2, h3]; simp only [Real.norm_eq_abs, sq_abs]; ring
      have hu_abs : |z 0 - u_b| ≤ δ := abs_le.mpr ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
      have hu_sq : (z 0 - u_b) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hδ_pos.le).mpr hu_abs
      have hv_sq : ‖v‖ ^ 2 ≤ (2 * δ) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hv_le_2δ
      have hle : ‖z - z_b‖ ^ 2 ≤ (3 * δ) ^ 2 := by
        nlinarith [hsq, hu_sq, hv_sq, hδ_pos]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle
    have hz_in_ball : z ∈ Metric.closedBall z_b (δ_W / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith
    have hzb_in_ball : z_b ∈ Metric.closedBall z_b (δ_W / 4) := by
      rw [Metric.mem_closedBall, dist_self]; linarith
    let A := admSpatialBlock4 g₁ z
    have hA_sym : A.IsSymm := by
      ext i j
      exact congrFun (congrFun (hg₁_lor.symm z hz_W).eq (spatialIdx4 i)) (spatialIdx4 j)
    have hBA_bd : ∀ i j : Fin 3, |H_b i j - A i j| ≤ (3 / 100 : ℝ) * η := by
      intro i j
      have h1 := hlip_zb z_b hzb_in_ball z hz_in_ball i j
      rw [norm_sub_rev] at h1
      have h2 : M_dg * ‖z - z_b‖ ≤ M_dg * (3 * δ) :=
        mul_le_mul_of_nonneg_left hzzb_le_3δ hM_dg_nn
      nlinarith [h1, h2, hη_lo]
    -- Surjectivity of `A.mulVecLin` from coercivity `(99 / 100) * ‖w‖ ^ 2 ≤ wᵀ A w`.
    have hA_inj : Function.Injective A.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
      let w : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm u
      have hw_coerc := (hnear_z.2.1 w).1
      have hfun : (fun i => w i) = u := by ext i; simp [w]
      rw [hfun, hu, dotProduct_zero] at hw_coerc
      have hw0 : ‖w‖ = 0 := by
        have hsq0 : ‖w‖ ^ 2 ≤ 0 := by linarith
        exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      have hw_eq0 : w = 0 := norm_eq_zero.mp hw0
      ext i
      have : w i = 0 := by rw [hw_eq0]; rfl
      simpa [w] using this
    obtain ⟨y, hy_eq⟩ := LinearMap.injective_iff_surjective.mp hA_inj (H_b.mulVec v3)
    change A.mulVec y = H_b.mulVec v3 at hy_eq
    let d3 : Fin 3 → ℝ := fun i => y i - v3 i
    let d_vec : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm d3
    have hd_norm_sq : ‖d_vec‖ ^ 2 = ∑ i : Fin 3, (d3 i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [d_vec, Real.norm_eq_abs, sq_abs]
    have hv_norm_sq : ‖v‖ ^ 2 = ∑ i : Fin 3, (v3 i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [v3, Real.norm_eq_abs, sq_abs]
    have hAd_eq : A.mulVec d3 = (H_b - A).mulVec v3 := by
      have hd_sub : d3 = y - v3 := rfl
      rw [hd_sub, Matrix.mulVec_sub, hy_eq, Matrix.sub_mulVec]
    have halg_id :
        dotProduct y (A.mulVec y) =
          frozenConeQuad H_b x_b (spatialPart4 z) +
          dotProduct v3 ((H_b - A).mulVec v3) +
          dotProduct d3 (A.mulVec d3) := by
      have hy_sum : y = v3 + d3 := by ext i; rw [Pi.add_apply]; dsimp only [d3]; ring
      have hlhs : dotProduct y (A.mulVec y) =
          dotProduct v3 (H_b.mulVec v3) + dotProduct d3 (H_b.mulVec v3) := by
        rw [hy_eq, hy_sum, add_dotProduct]
      have hsym_vd : dotProduct v3 (A.mulVec d3) = dotProduct d3 (A.mulVec v3) := by
        have hA01 : A 0 1 = A 1 0 := congrFun (congrFun hA_sym.eq 1) 0
        have hA02 : A 0 2 = A 2 0 := congrFun (congrFun hA_sym.eq 2) 0
        have hA12 : A 1 2 = A 2 1 := congrFun (congrFun hA_sym.eq 2) 1
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hA01, hA02, hA12]; ring
      have hrhs :
          dotProduct v3 ((H_b - A).mulVec v3) + dotProduct d3 (A.mulVec d3) =
            dotProduct d3 (H_b.mulVec v3) := by
        rw [← hAd_eq, hsym_vd, ← dotProduct_add, ← Matrix.mulVec_add, ← hy_sum, hy_eq]
      unfold frozenConeQuad
      change dotProduct y (A.mulVec y) =
        dotProduct v3 (H_b.mulVec v3) +
          dotProduct v3 ((H_b - A).mulVec v3) +
          dotProduct d3 (A.mulVec d3)
      linarith only [hlhs, hrhs]
    have hbilin_bd : ∀ (u w : Fin 3 → ℝ),
        dotProduct u ((H_b - A).mulVec w) ≤
          ((9 / 200 : ℝ) * η) * (∑ i : Fin 3, (u i) ^ 2) +
          ((9 / 200 : ℝ) * η) * (∑ j : Fin 3, (w j) ^ 2) := by
      intro u w
      have h1 : dotProduct u ((H_b - A).mulVec w) ≤
          ∑ i : Fin 3, ∑ j : Fin 3, |u i * (H_b i j - A i j) * w j| := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
        refine le_trans (le_abs_self _) ?_
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        rw [← mul_assoc]
      have h2 : (∑ i : Fin 3, ∑ j : Fin 3, |u i * (H_b i j - A i j) * w j|) ≤
          ∑ i : Fin 3, ∑ j : Fin 3,
            ((3 / 100 : ℝ) * η) * ((1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (w j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hrw : |u i * (H_b i j - A i j) * w j| = |H_b i j - A i j| * (|u i| * |w j|) := by
          simp only [abs_mul]; ring
        rw [hrw]
        have ham : |u i| * |w j| ≤ (1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (w j) ^ 2 := by
          nlinarith [sq_nonneg (|u i| - |w j|), sq_abs (u i), sq_abs (w j)]
        exact mul_le_mul (hBA_bd i j) ham (by positivity) (by positivity)
      have h3 : (∑ i : Fin 3, ∑ j : Fin 3,
            ((3 / 100 : ℝ) * η) * ((1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (w j) ^ 2)) =
          ((9 / 200 : ℝ) * η) * (∑ i : Fin 3, (u i) ^ 2) +
          ((9 / 200 : ℝ) * η) * (∑ j : Fin 3, (w j) ^ 2) := by
        simp only [Fin.sum_univ_three]; ring
      linarith
    have hSx_coerc : (99 / 100 : ℝ) * (∑ i : Fin 3, (d3 i) ^ 2) ≤ dotProduct d3 (A.mulVec d3) := by
      have hc := (hnear_z.2.1 d_vec).1
      rw [hd_norm_sq] at hc
      have hfun : (fun i => d_vec i) = d3 := by ext i; simp [d_vec]
      rwa [hfun] at hc
    have hSx_ub : dotProduct d3 (A.mulVec d3) ≤
        ((9 / 200 : ℝ) * η) * (∑ i : Fin 3, (d3 i) ^ 2) +
        ((9 / 200 : ℝ) * η) * (∑ j : Fin 3, (v3 j) ^ 2) := by
      rw [hAd_eq]; exact hbilin_bd d3 v3
    have hSx_le : dotProduct d3 (A.mulVec d3) ≤ ((9 / 100 : ℝ) * η) * ‖v‖ ^ 2 := by
      rw [hv_norm_sq]
      have hd_nn : 0 ≤ ∑ i : Fin 3, (d3 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [hSx_coerc, hSx_ub, hη_hi, hd_nn]
    have hvv_le : dotProduct v3 ((H_b - A).mulVec v3) ≤ ((9 / 100 : ℝ) * η) * ‖v‖ ^ 2 := by
      have hb := hbilin_bd v3 v3
      rw [hv_norm_sq]; linarith
    have hyAy_le :
        dotProduct y (A.mulVec y) ≤ ((1 + η / 2) * frozenConeRadius u_b δ η (z 0)) ^ 2 := by
      rw [halg_id]
      nlinarith [hcone, hSx_le, hvv_le, hv_sq_R, hη_pos, sq_nonneg (η * frozenConeRadius u_b δ η (z 0))]
    -- Lift `y` to `Y : Fin 4 → ℝ` so `(g₁ z).mulVec Y = ω_cone`!
    let Y : Fin 4 → ℝ := ![- ((1 + η / 2) * frozenConeRadius u_b δ η (z 0)), y 0, y 1, y 2]
    let ω_cone : Fin 4 → ℝ := (g₁ z).mulVec Y
    have hω_0 : ω_cone 0 = (1 + η / 2) * frozenConeRadius u_b δ η (z 0) := by
      dsimp only [ω_cone, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_four]
      have hs := hg₁_sync z hz_W
      have h01 := (hs.2 0).1
      have h02 := (hs.2 1).1
      have h03 := (hs.2 2).1
      change g₁ z 0 1 = 0 at h01
      change g₁ z 0 2 = 0 at h02
      change g₁ z 0 3 = 0 at h03
      simp [Y, hs.1, h01, h02, h03]
    have hω_i : ∀ i : Fin 3, ω_cone (spatialIdx4 i) = (H_b.mulVec v3) i := by
      intro i
      rw [← hy_eq]
      dsimp only [ω_cone, A, admSpatialBlock4, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_four, Fin.sum_univ_three]
      have hs := hg₁_sync z hz_W
      fin_cases i
      · have hi0 := (hs.2 0).2; change g₁ z 1 0 = 0 at hi0; simp [Y, hi0, spatialIdx4]
      · have hi0 := (hs.2 1).2; change g₁ z 2 0 = 0 at hi0; simp [Y, hi0, spatialIdx4]
      · have hi0 := (hs.2 2).2; change g₁ z 3 0 = 0 at hi0; simp [Y, hi0, spatialIdx4]
    have hginv_ω :
        (∑ α : Fin 4, ∑ β : Fin 4, (g₁ z)⁻¹ α β * ω_cone α * ω_cone β) ≤ 0 := by
      have hinvY : (g₁ z)⁻¹.mulVec ω_cone = Y := by
        dsimp only [ω_cone]
        rw [Matrix.mulVec_mulVec, (g4_mul_inv_of_lorentzian hg₁_lor hz_W).2.1, Matrix.one_mulVec]
      have hquad_eq :
          (∑ α : Fin 4, ∑ β : Fin 4, (g₁ z)⁻¹ α β * ω_cone α * ω_cone β) =
            dotProduct Y ((g₁ z).mulVec Y) := by
        have h1 : (∑ α : Fin 4, ∑ β : Fin 4, (g₁ z)⁻¹ α β * ω_cone α * ω_cone β) =
            dotProduct ω_cone ((g₁ z)⁻¹.mulVec ω_cone) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
        rw [h1, hinvY]
        exact dotProduct_comm _ _
      rw [hquad_eq, hnear_z.1 Y]
      have hY_sp : (fun i : Fin 3 => Y (spatialIdx4 i)) = y := by
        ext i; fin_cases i <;> rfl
      rw [hY_sp]
      have hY0 : (Y 0) ^ 2 = ((1 + η / 2) * frozenConeRadius u_b δ η (z 0)) ^ 2 := by
        simp [Y]
      change -(Y 0) ^ 2 + dotProduct y (A.mulVec y) ≤ 0
      linarith [hY0, hyAy_le]
    have hω_fut : 0 ≤ ∑ α : Fin 4, syncUnitE0 α * ω_cone α := by
      rw [Fin.sum_univ_four]
      simp only [syncUnitE0, ↓reduceIte, one_mul, zero_mul, add_zero,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 0 by decide]
      rw [hω_0]
      positivity
    have hunit1 : dotProduct syncUnitE0 ((g₁ z).mulVec syncUnitE0) = -1 := by
      simp [syncUnitE0, dotProduct, Matrix.mulVec, (hg₁_sync z hz_W).1]
    have hpair_ω : 0 ≤ ∑ μ : Fin 4, ω_cone μ * J z μ :=
      (isFutureCausalRel4_strict_and_covec_nonneg hg₁_lor hz_W hunit1 (hJ_causal z hz_U)).2
        ω_cone hginv_ω hω_fut
    have hgrad_eq :
        (∑ μ : Fin 4, (- pderivE4 μ χ z) * J z μ) =
          c_z * ∑ μ : Fin 4, ω_cone μ * J z μ := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have hp1 := hpdi 0
      have hp2 := hpdi 1
      have hp3 := hpdi 2
      have hw1 := hω_i 0
      have hw2 := hω_i 1
      have hw3 := hω_i 2
      change pderivE4 1 χ z = _ at hp1
      change pderivE4 2 χ z = _ at hp2
      change pderivE4 3 χ z = _ at hp3
      change ω_cone 1 = _ at hw1
      change ω_cone 2 = _ at hw2
      change ω_cone 3 = _ at hw3
      rw [hpd0, hp1, hp2, hp3, hω_0, hw1, hw2, hw3]; ring
    rw [hgrad_eq]
    exact mul_nonneg hcz_nn hpair_ω
  · -- Strictly outside the frozen cone: `Φ_z < 0`, so `deriv smoothTransition Φ_z = 0` (`c_z = 0`)!
    push Not at hcone
    have hΦ_neg : Φ_z < 0 := div_neg_of_neg_of_pos (by dsimp only [Φ_z]; linarith) hκ_pos
    have hst_ev : Real.smoothTransition =ᶠ[nhds Φ_z] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hΦ_neg] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    have hderiv0 : deriv Real.smoothTransition Φ_z = 0 := by
      rw [hst_ev.deriv_eq, deriv_const]
    dsimp only [Φ_z] at hderiv0
    rw [Fin.sum_univ_four]
    have hp1 := hpdi 0
    have hp2 := hpdi 1
    have hp3 := hpdi 2
    change pderivE4 1 χ z = _ at hp1
    change pderivE4 2 χ z = _ at hp2
    change pderivE4 3 χ z = _ at hp3
    rw [hpd0, hp1, hp2, hp3, hderiv0]
    norm_num

private lemma mkBoxPt4_coords (u x0 x1 x2 : ℝ) :
    (mkBoxPt4 u x0 x1 x2) 0 = u ∧
    (spatialPart4 (mkBoxPt4 u x0 x1 x2)) 0 = x0 ∧
    (spatialPart4 (mkBoxPt4 u x0 x1 x2)) 1 = x1 ∧
    (spatialPart4 (mkBoxPt4 u x0 x1 x2)) 2 = x2 ∧
    (mkBoxPt4 u x0 x1 x2) 1 = x0 ∧
    (mkBoxPt4 u x0 x1 x2) 2 = x1 ∧
    (mkBoxPt4 u x0 x1 x2) 3 = x2 := by
  simp [mkBoxPt4, mkSpacetimePt4, mkVec3, spatialPart4]

private def boxClamp1 (lo hi t : ℝ) : ℝ :=
  max lo (min hi t)

private lemma boxClamp1_mem {lo hi : ℝ} (hle : lo ≤ hi) (t : ℝ) :
    boxClamp1 lo hi t ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

private lemma boxClamp1_eq {lo hi t : ℝ} (ht : t ∈ Icc lo hi) :
    boxClamp1 lo hi t = t := by
  unfold boxClamp1
  rw [min_eq_right ht.2, max_eq_right ht.1]

private def boxClampPt4 (z_b : SpacetimePt4) (δ : ℝ) (u x0 x1 x2 : ℝ) : SpacetimePt4 :=
  mkBoxPt4
    (boxClamp1 (z_b 0 - δ) (z_b 0) u)
    (boxClamp1 (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ) x0)
    (boxClamp1 (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ) x1)
    (boxClamp1 (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ) x2)

private lemma mkBoxPt4_in_closedBall_4δ {z_b : SpacetimePt4} {δ r_ball : ℝ}
    (hδ_pos : 0 < δ) (h4δ_le : 4 * δ ≤ r_ball)
    {u x0 x1 x2 : ℝ}
    (hu : u ∈ Icc (z_b 0 - δ) (z_b 0))
    (hx0 : x0 ∈ Icc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ))
    (hx1 : x1 ∈ Icc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ))
    (hx2 : x2 ∈ Icc (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ)) :
    mkBoxPt4 u x0 x1 x2 ∈ Metric.closedBall z_b r_ball := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  obtain ⟨c0, _, _, _, c1, c2, c3⟩ := mkBoxPt4_coords u x0 x1 x2
  have zb1 : z_b 1 = spatialPart4 z_b 0 := rfl
  have zb2 : z_b 2 = spatialPart4 z_b 1 := rfl
  have zb3 : z_b 3 = spatialPart4 z_b 2 := rfl
  have hsq : ‖mkBoxPt4 u x0 x1 x2 - z_b‖ ^ 2 =
      (u - z_b 0) ^ 2 + (x0 - spatialPart4 z_b 0) ^ 2 +
      (x1 - spatialPart4 z_b 1) ^ 2 + (x2 - spatialPart4 z_b 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, c0, c1, c2, c3, zb1, zb2, zb3, Real.norm_eq_abs, sq_abs]
  have hu_sq : (u - z_b 0) ^ 2 ≤ δ ^ 2 := by nlinarith [hu.1, hu.2]
  have hx0_sq : (x0 - spatialPart4 z_b 0) ^ 2 ≤ 4 * δ ^ 2 := by nlinarith [hx0.1, hx0.2]
  have hx1_sq : (x1 - spatialPart4 z_b 1) ^ 2 ≤ 4 * δ ^ 2 := by nlinarith [hx1.1, hx1.2]
  have hx2_sq : (x2 - spatialPart4 z_b 2) ^ 2 ≤ 4 * δ ^ 2 := by nlinarith [hx2.1, hx2.2]
  have hle16 : ‖mkBoxPt4 u x0 x1 x2 - z_b‖ ^ 2 ≤ (4 * δ) ^ 2 := by
    nlinarith [hsq, hu_sq, hx0_sq, hx1_sq, hx2_sq]
  have h4δ : ‖mkBoxPt4 u x0 x1 x2 - z_b‖ ≤ 4 * δ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle16
  linarith

private lemma boxClampPt4_in_closedBall {z_b : SpacetimePt4} {δ r_ball : ℝ}
    (hδ_pos : 0 < δ) (h4δ_le : 4 * δ ≤ r_ball) (u x0 x1 x2 : ℝ) :
    boxClampPt4 z_b δ u x0 x1 x2 ∈ Metric.closedBall z_b r_ball :=
  mkBoxPt4_in_closedBall_4δ hδ_pos h4δ_le
    (boxClamp1_mem (by linarith) u)
    (boxClamp1_mem (by linarith) x0)
    (boxClamp1_mem (by linarith) x1)
    (boxClamp1_mem (by linarith) x2)

private lemma boxClampPt4_eq {z_b : SpacetimePt4} {δ : ℝ}
    {u x0 x1 x2 : ℝ}
    (hu : u ∈ Icc (z_b 0 - δ) (z_b 0))
    (hx0 : x0 ∈ Icc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ))
    (hx1 : x1 ∈ Icc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ))
    (hx2 : x2 ∈ Icc (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ)) :
    boxClampPt4 z_b δ u x0 x1 x2 = mkBoxPt4 u x0 x1 x2 := by
  unfold boxClampPt4
  rw [boxClamp1_eq hu, boxClamp1_eq hx0, boxClamp1_eq hx1, boxClamp1_eq hx2]

private lemma boxClampPt4_cont (z_b : SpacetimePt4) (δ : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => boxClampPt4 z_b δ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold boxClampPt4 boxClamp1
  refine mkBoxPt4_cont.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)))
  · exact continuous_const.max (continuous_const.min continuous_fst)
  · exact continuous_const.max (continuous_const.min (continuous_fst.comp continuous_snd))
  · exact continuous_const.max (continuous_const.min (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  · exact continuous_const.max (continuous_const.min (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private lemma intervalIntegral_subinterval_le_of_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    {A a b B : ℝ} (hAa : A ≤ a) (hab : a ≤ b) (hbB : b ≤ B)
    (hnn : ∀ t ∈ Icc A B, 0 ≤ f t) :
    (∫ t in a..b, f t) ≤ ∫ t in A..B, f t := by
  have hAb : A ≤ b := le_trans hAa hab
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) A a) (hf.intervalIntegrable (μ := volume) a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) A b) (hf.intervalIntegrable (μ := volume) b B)
  have hnn1 : 0 ≤ ∫ t in A..a, f t :=
    intervalIntegral.integral_nonneg hAa fun t ht => hnn t ⟨ht.1, le_trans ht.2 (le_trans hab hbB)⟩
  have hnn2 : 0 ≤ ∫ t in b..B, f t :=
    intervalIntegral.integral_nonneg hbB fun t ht => hnn t ⟨le_trans hAb ht.1, ht.2⟩
  linarith

private lemma iteratedIntegral3_cont_and_swap {F : ℝ × ℝ × ℝ × ℝ → ℝ} (hF : Continuous F)
    (a0 b0 a1 b1 a2 b2 : ℝ) :
    Continuous (fun u : ℝ =>
      ∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, F (u, x0, x1, x2)) ∧
    ∀ u_a s : ℝ,
      (∫ u in u_a..s, ∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, F (u, x0, x1, x2)) =
      (∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, ∫ u in u_a..s, F (u, x0, x1, x2)) := by
  let g2 : (ℝ × ℝ) × ℝ → ℝ := fun p => ∫ x2 in a2..b2, F (p.1.1, p.1.2, p.2, x2)
  have hg2 : Continuous g2 := by
    have hmap : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1.1, q.1.1.2, q.1.2, q.2)) :=
      Continuous.prodMk (continuous_fst.comp (continuous_fst.comp continuous_fst))
        (Continuous.prodMk (continuous_snd.comp (continuous_fst.comp continuous_fst))
          (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (ℝ × ℝ) × ℝ) x2 => F (p.1.1, p.1.2, p.2, x2)) (hF.comp hmap) a2 b2
  let g1 : ℝ × ℝ → ℝ := fun p => ∫ x1 in a1..b1, g2 (p, x1)
  have hg1 : Continuous g1 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) x1 => g2 (p, x1)) hg2 a1 b1
  let g0 : ℝ → ℝ := fun u => ∫ x0 in a0..b0, g1 (u, x0)
  have hg0 : Continuous g0 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u x0 => g1 (u, x0)) hg1 a0 b0
  refine ⟨hg0, fun u_a s => ?_⟩
  change (∫ u in u_a..s, ∫ x0 in a0..b0, g1 (u, x0)) = _
  rw [intervalIntegral_swap_continuous hg1 u_a s a0 b0]
  refine intervalIntegral.integral_congr fun x0 _ => ?_
  change (∫ u in u_a..s, ∫ x1 in a1..b1, g2 ((u, x0), x1)) = _
  have hg2_x0 : Continuous (fun q : ℝ × ℝ => g2 ((q.1, x0), q.2)) :=
    hg2.comp (Continuous.prodMk (continuous_fst.prodMk continuous_const) continuous_snd)
  rw [intervalIntegral_swap_continuous hg2_x0 u_a s a1 b1]
  refine intervalIntegral.integral_congr fun x1 _ => ?_
  change (∫ u in u_a..s, ∫ x2 in a2..b2, F (u, x0, x1, x2)) = _
  have hF_x01 : Continuous (fun q : ℝ × ℝ => F (q.1, x0, x1, q.2)) :=
    hF.comp (Continuous.prodMk continuous_fst
      (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_snd)))
  exact intervalIntegral_swap_continuous hF_x01 u_a s a2 b2

private lemma iteratedIntegral3_add {G₁ G₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hG₁ : Continuous G₁) (hG₂ : Continuous G₂)
    (a0 b0 a1 b1 a2 b2 u : ℝ) :
    (∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, (G₁ (u, x0, x1, x2) + G₂ (u, x0, x1, x2))) =
    (∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) +
    (∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₂ (u, x0, x1, x2)) := by
  have hc1 : Continuous (fun p : (ℝ × ℝ) × ℝ => G₁ (u, p.1.1, p.1.2, p.2)) :=
    hG₁.comp (Continuous.prodMk continuous_const
      (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
  have hc2 : Continuous (fun p : (ℝ × ℝ) × ℝ => G₂ (u, p.1.1, p.1.2, p.2)) :=
    hG₂.comp (Continuous.prodMk continuous_const
      (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
  have hstep2 : ∀ x0 x1 : ℝ,
      (∫ x2 in a2..b2, (G₁ (u, x0, x1, x2) + G₂ (u, x0, x1, x2))) =
      (∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) + (∫ x2 in a2..b2, G₂ (u, x0, x1, x2)) :=
    fun x0 x1 => intervalIntegral.integral_add
      ((hc1.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => (x0, x1)) continuous_id)).intervalIntegrable (μ := volume) a2 b2)
      ((hc2.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => (x0, x1)) continuous_id)).intervalIntegrable (μ := volume) a2 b2)
  simp_rw [hstep2]
  have hi1 : Continuous (fun p : ℝ × ℝ => ∫ x2 in a2..b2, G₁ (u, p.1, p.2, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) x2 => G₁ (u, p.1, p.2, x2)) hc1 a2 b2
  have hi2 : Continuous (fun p : ℝ × ℝ => ∫ x2 in a2..b2, G₂ (u, p.1, p.2, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) x2 => G₂ (u, p.1, p.2, x2)) hc2 a2 b2
  have hstep1 : ∀ x0 : ℝ,
      (∫ x1 in a1..b1, ((∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) + (∫ x2 in a2..b2, G₂ (u, x0, x1, x2)))) =
      (∫ x1 in a1..b1, ∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) +
      (∫ x1 in a1..b1, ∫ x2 in a2..b2, G₂ (u, x0, x1, x2)) :=
    fun x0 => intervalIntegral.integral_add
      ((hi1.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => x0) continuous_id)).intervalIntegrable (μ := volume) a1 b1)
      ((hi2.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => x0) continuous_id)).intervalIntegrable (μ := volume) a1 b1)
  simp_rw [hstep1]
  have ho1 : Continuous (fun x0 => ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x0 x1 => ∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) hi1 a1 b1
  have ho2 : Continuous (fun x0 => ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₂ (u, x0, x1, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x0 x1 => ∫ x2 in a2..b2, G₂ (u, x0, x1, x2)) hi2 a1 b1
  exact intervalIntegral.integral_add (ho1.intervalIntegrable (μ := volume) a0 b0) (ho2.intervalIntegrable (μ := volume) a0 b0)

private lemma iteratedIntegral3_sub {G₁ G₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hG₁ : Continuous G₁) (hG₂ : Continuous G₂)
    (a0 b0 a1 b1 a2 b2 u₁ u₂ : ℝ) :
    (∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, (G₁ (u₁, x0, x1, x2) - G₂ (u₂, x0, x1, x2))) =
    (∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₁ (u₁, x0, x1, x2)) -
    (∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₂ (u₂, x0, x1, x2)) := by
  have hc1 : Continuous (fun p : (ℝ × ℝ) × ℝ => G₁ (u₁, p.1.1, p.1.2, p.2)) :=
    hG₁.comp (Continuous.prodMk continuous_const
      (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
  have hc2 : Continuous (fun p : (ℝ × ℝ) × ℝ => G₂ (u₂, p.1.1, p.1.2, p.2)) :=
    hG₂.comp (Continuous.prodMk continuous_const
      (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
  have hstep2 : ∀ x0 x1 : ℝ,
      (∫ x2 in a2..b2, (G₁ (u₁, x0, x1, x2) - G₂ (u₂, x0, x1, x2))) =
      (∫ x2 in a2..b2, G₁ (u₁, x0, x1, x2)) - (∫ x2 in a2..b2, G₂ (u₂, x0, x1, x2)) :=
    fun x0 x1 => intervalIntegral.integral_sub
      ((hc1.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => (x0, x1)) continuous_id)).intervalIntegrable (μ := volume) a2 b2)
      ((hc2.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => (x0, x1)) continuous_id)).intervalIntegrable (μ := volume) a2 b2)
  simp_rw [hstep2]
  have hi1 : Continuous (fun p : ℝ × ℝ => ∫ x2 in a2..b2, G₁ (u₁, p.1, p.2, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) x2 => G₁ (u₁, p.1, p.2, x2)) hc1 a2 b2
  have hi2 : Continuous (fun p : ℝ × ℝ => ∫ x2 in a2..b2, G₂ (u₂, p.1, p.2, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) x2 => G₂ (u₂, p.1, p.2, x2)) hc2 a2 b2
  have hstep1 : ∀ x0 : ℝ,
      (∫ x1 in a1..b1, ((∫ x2 in a2..b2, G₁ (u₁, x0, x1, x2)) - (∫ x2 in a2..b2, G₂ (u₂, x0, x1, x2)))) =
      (∫ x1 in a1..b1, ∫ x2 in a2..b2, G₁ (u₁, x0, x1, x2)) -
      (∫ x1 in a1..b1, ∫ x2 in a2..b2, G₂ (u₂, x0, x1, x2)) :=
    fun x0 => intervalIntegral.integral_sub
      ((hi1.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => x0) continuous_id)).intervalIntegrable (μ := volume) a1 b1)
      ((hi2.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => x0) continuous_id)).intervalIntegrable (μ := volume) a1 b1)
  simp_rw [hstep1]
  have ho1 : Continuous (fun x0 => ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₁ (u₁, x0, x1, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x0 x1 => ∫ x2 in a2..b2, G₁ (u₁, x0, x1, x2)) hi1 a1 b1
  have ho2 : Continuous (fun x0 => ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₂ (u₂, x0, x1, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x0 x1 => ∫ x2 in a2..b2, G₂ (u₂, x0, x1, x2)) hi2 a1 b1
  exact intervalIntegral.integral_sub (ho1.intervalIntegrable (μ := volume) a0 b0) (ho2.intervalIntegrable (μ := volume) a0 b0)

private lemma iteratedIntegral3_mono {G₁ G₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hG₁ : Continuous G₁) (hG₂ : Continuous G₂)
    {a0 b0 a1 b1 a2 b2 : ℝ} (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (u : ℝ) (hle : ∀ x0 x1 x2 : ℝ, G₁ (u, x0, x1, x2) ≤ G₂ (u, x0, x1, x2)) :
    (∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) ≤
    (∫ x0 in a0..b0, ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₂ (u, x0, x1, x2)) := by
  have hcL : Continuous (fun p : (ℝ × ℝ) × ℝ => G₁ (u, p.1.1, p.1.2, p.2)) :=
    hG₁.comp (Continuous.prodMk continuous_const
      (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
  have hcR : Continuous (fun p : (ℝ × ℝ) × ℝ => G₂ (u, p.1.1, p.1.2, p.2)) :=
    hG₂.comp (Continuous.prodMk continuous_const
      (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
  have hm2 : ∀ x0 x1 : ℝ,
      (∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) ≤ ∫ x2 in a2..b2, G₂ (u, x0, x1, x2) :=
    fun x0 x1 => intervalIntegral.integral_mono_on h2
      ((hcL.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => (x0, x1)) continuous_id)).intervalIntegrable (μ := volume) a2 b2)
      ((hcR.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => (x0, x1)) continuous_id)).intervalIntegrable (μ := volume) a2 b2)
      fun x2 _ => hle x0 x1 x2
  have hiL : Continuous (fun p : ℝ × ℝ => ∫ x2 in a2..b2, G₁ (u, p.1, p.2, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) x2 => G₁ (u, p.1, p.2, x2)) hcL a2 b2
  have hiR : Continuous (fun p : ℝ × ℝ => ∫ x2 in a2..b2, G₂ (u, p.1, p.2, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) x2 => G₂ (u, p.1, p.2, x2)) hcR a2 b2
  have hm1 : ∀ x0 : ℝ,
      (∫ x1 in a1..b1, ∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) ≤
      (∫ x1 in a1..b1, ∫ x2 in a2..b2, G₂ (u, x0, x1, x2)) :=
    fun x0 => intervalIntegral.integral_mono_on h1
      ((hiL.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => x0) continuous_id)).intervalIntegrable (μ := volume) a1 b1)
      ((hiR.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => x0) continuous_id)).intervalIntegrable (μ := volume) a1 b1)
      fun x1 _ => hm2 x0 x1
  have hoL : Continuous (fun x0 => ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x0 x1 => ∫ x2 in a2..b2, G₁ (u, x0, x1, x2)) hiL a1 b1
  have hoR : Continuous (fun x0 => ∫ x1 in a1..b1, ∫ x2 in a2..b2, G₂ (u, x0, x1, x2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x0 x1 => ∫ x2 in a2..b2, G₂ (u, x0, x1, x2)) hiR a1 b1
  exact intervalIntegral.integral_mono_on h0
    (hoL.intervalIntegrable (μ := volume) a0 b0) (hoR.intervalIntegrable (μ := volume) a0 b0) fun x0 _ => hm1 x0

/-- 4D rectangular-box divergence Gronwall lemma for an opaque smooth vector field `P`:
if `P μ` vanishes on the 6 spatial faces, `0 ≤ P 0`, `∑_μ ∂_μ (P μ) ≤ C_div * P 0`,
`δ ≤ 1 / (2 * C_div)`, and `0 < P 0 z_b`, then `0 < P 0 (z_b 0 - δ, x_a)` at some `x_a`. -/
private lemma box_divergence_energy_gronwall
    {U_box : Set SpacetimePt4} (hU_open : IsOpen U_box)
    {z_b : SpacetimePt4} {r_ball δ C_div : ℝ}
    (hδ_pos : 0 < δ) (h4δ_le : 4 * δ ≤ r_ball)
    (hball_sub_U : Metric.closedBall z_b r_ball ⊆ U_box)
    {P : Fin 4 → SpacetimePt4 → ℝ}
    (hP_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (P μ) U_box)
    (hP0_nn : ∀ z ∈ Metric.closedBall z_b r_ball, 0 ≤ P 0 z)
    (hP_face : ∀ (μ : Fin 4) {u x0 x1 x2 : ℝ},
      u ∈ Icc (z_b 0 - δ) (z_b 0) →
      ((x0 = spatialPart4 z_b 0 - 2 * δ ∨ x0 = spatialPart4 z_b 0 + 2 * δ) ∨
       (x1 = spatialPart4 z_b 1 - 2 * δ ∨ x1 = spatialPart4 z_b 1 + 2 * δ) ∨
       (x2 = spatialPart4 z_b 2 - 2 * δ ∨ x2 = spatialPart4 z_b 2 + 2 * δ)) →
      P μ (mkBoxPt4 u x0 x1 x2) = 0)
    (hP_div : ∀ z ∈ Metric.closedBall z_b r_ball,
      z 0 ∈ Icc (z_b 0 - δ) (z_b 0) →
      pderivE4 0 (P 0) z +
        pderivE4 (spatialIdx4 0) (P (spatialIdx4 0)) z +
        pderivE4 (spatialIdx4 1) (P (spatialIdx4 1)) z +
        pderivE4 (spatialIdx4 2) (P (spatialIdx4 2)) z ≤
      C_div * P 0 z)
    (hC_pos : 0 < C_div) (hδ_C : δ ≤ 1 / (2 * C_div))
    (hP0_zb_pos : 0 < P 0 z_b) :
    ∃ x_a : Vec3, 0 < P 0 (mkSpacetimePt4 (z_b 0 - δ) x_a) := by
  have hzb_ball : z_b ∈ Metric.closedBall z_b r_ball := by
    rw [Metric.mem_closedBall, dist_self]; linarith
  have hzb_U : z_b ∈ U_box := hball_sub_U hzb_ball
  have hP_diff : ∀ μ : Fin 4, ∀ z ∈ U_box, DifferentiableAt ℝ (P μ) z :=
    fun μ z hz => ((hP_cd μ).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
  have hpd_P_cont : ∀ μ : Fin 4, ContinuousOn (pderivE4 μ (P μ)) U_box :=
    fun μ => (contDiffOn_pderivE4 hU_open (n := (1 : ℕ))
      ((hP_cd μ).of_le (by simp)) μ).continuousOn
  have hcomp_cont : ∀ {F : SpacetimePt4 → ℝ}, ContinuousOn F U_box →
      Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F (boxClampPt4 z_b δ p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    fun hF => hF.comp_continuous (boxClampPt4_cont z_b δ) fun p =>
      hball_sub_U (boxClampPt4_in_closedBall hδ_pos h4δ_le p.1 p.2.1 p.2.2.1 p.2.2.2)
  have ha0b0 : spatialPart4 z_b 0 - 2 * δ ≤ spatialPart4 z_b 0 + 2 * δ := by linarith
  have ha1b1 : spatialPart4 z_b 1 - 2 * δ ≤ spatialPart4 z_b 1 + 2 * δ := by linarith
  have ha2b2 : spatialPart4 z_b 2 - 2 * δ ≤ spatialPart4 z_b 2 + 2 * δ := by linarith
  have huab : z_b 0 - δ ≤ z_b 0 := by linarith
  let f0 : ℝ × ℝ × ℝ × ℝ → ℝ := fun p => P 0 (boxClampPt4 z_b δ p.1 p.2.1 p.2.2.1 p.2.2.2)
  let df : Fin 4 → ℝ × ℝ × ℝ × ℝ → ℝ := fun μ p =>
    pderivE4 μ (P μ) (boxClampPt4 z_b δ p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hf0_cont : Continuous f0 := hcomp_cont (hP_cd 0).continuousOn
  have hdf_cont : ∀ μ : Fin 4, Continuous (df μ) := fun μ => hcomp_cont (hpd_P_cont μ)
  let E : ℝ → ℝ := fun u =>
    ∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
      ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
        ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ), f0 (u, x0, x1, x2)
  obtain ⟨hE_cont, _⟩ := iteratedIntegral3_cont_and_swap hf0_cont
    (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ)
    (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ)
    (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ)
  have hsp_int_zero : ∀ u ∈ Icc (z_b 0 - δ) (z_b 0),
      (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
        ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
          ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
            df (spatialIdx4 0) (u, x0, x1, x2)) = 0 ∧
      (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
        ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
          ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
            df (spatialIdx4 1) (u, x0, x1, x2)) = 0 ∧
      (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
        ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
          ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
            df (spatialIdx4 2) (u, x0, x1, x2)) = 0 := by
    intro u hu
    have hftc2 : ∀ x0 ∈ Icc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ),
        ∀ x1 ∈ Icc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ),
        (∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
          df (spatialIdx4 2) (u, x0, x1, x2)) = 0 := by
      intro x0 hx0 x1 hx1
      have hcongr : ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
            df (spatialIdx4 2) (u, x0, x1, x2) =
          ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
            pderivE4 (spatialIdx4 2) (P (spatialIdx4 2)) (mkBoxPt4 u x0 x1 x2) := by
        refine intervalIntegral.integral_congr fun x2 hx2 => ?_
        rw [Set.uIcc_of_le ha2b2] at hx2
        dsimp only [df]; rw [boxClampPt4_eq hu hx0 hx1 hx2]
      have hint : IntervalIntegrable
          (fun x2 => pderivE4 (spatialIdx4 2) (P (spatialIdx4 2)) (mkBoxPt4 u x0 x1 x2))
          volume (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ) := by
        have hcont1 : Continuous (fun x2 => df (spatialIdx4 2) (u, x0, x1, x2)) :=
          (hdf_cont (spatialIdx4 2)).comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id)))
        exact (hcont1.intervalIntegrable _ _).congr fun x2 hx2 => by
          have hx2' : x2 ∈ Icc (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ) := by
            rw [Set.uIoc_of_le ha2b2] at hx2; exact ⟨hx2.1.le, hx2.2⟩
          dsimp only [df]; rw [boxClampPt4_eq hu hx0 hx1 hx2']
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x2 => P (spatialIdx4 2) (mkBoxPt4 u x0 x1 x2))
        (fun x2 hx2 => by
          rw [Set.uIcc_of_le ha2b2] at hx2
          have hz_U := hball_sub_U (mkBoxPt4_in_closedBall_4δ hδ_pos h4δ_le hu hx0 hx1 hx2)
          exact (mkBoxPt4_hasDerivAt_coords (P (spatialIdx4 2)) u x0 x1 x2
            (hP_diff (spatialIdx4 2) _ hz_U)).2.2.2) hint]
      rw [hP_face _ hu (Or.inr (Or.inr (Or.inr rfl))),
          hP_face _ hu (Or.inr (Or.inr (Or.inl rfl))), sub_self]
    have hftc1 : ∀ x0 ∈ Icc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ),
        ∀ x2 ∈ Icc (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ),
        (∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
          df (spatialIdx4 1) (u, x0, x1, x2)) = 0 := by
      intro x0 hx0 x2 hx2
      have hcongr : ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
            df (spatialIdx4 1) (u, x0, x1, x2) =
          ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
            pderivE4 (spatialIdx4 1) (P (spatialIdx4 1)) (mkBoxPt4 u x0 x1 x2) := by
        refine intervalIntegral.integral_congr fun x1 hx1 => ?_
        rw [Set.uIcc_of_le ha1b1] at hx1
        dsimp only [df]; rw [boxClampPt4_eq hu hx0 hx1 hx2]
      have hint : IntervalIntegrable
          (fun x1 => pderivE4 (spatialIdx4 1) (P (spatialIdx4 1)) (mkBoxPt4 u x0 x1 x2))
          volume (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ) := by
        have hcont1 : Continuous (fun x1 => df (spatialIdx4 1) (u, x0, x1, x2)) :=
          (hdf_cont (spatialIdx4 1)).comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_const (Continuous.prodMk continuous_id continuous_const)))
        exact (hcont1.intervalIntegrable _ _).congr fun x1 hx1 => by
          have hx1' : x1 ∈ Icc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ) := by
            rw [Set.uIoc_of_le ha1b1] at hx1; exact ⟨hx1.1.le, hx1.2⟩
          dsimp only [df]; rw [boxClampPt4_eq hu hx0 hx1' hx2]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x1 => P (spatialIdx4 1) (mkBoxPt4 u x0 x1 x2))
        (fun x1 hx1 => by
          rw [Set.uIcc_of_le ha1b1] at hx1
          have hz_U := hball_sub_U (mkBoxPt4_in_closedBall_4δ hδ_pos h4δ_le hu hx0 hx1 hx2)
          exact (mkBoxPt4_hasDerivAt_coords (P (spatialIdx4 1)) u x0 x1 x2
            (hP_diff (spatialIdx4 1) _ hz_U)).2.2.1) hint]
      rw [hP_face _ hu (Or.inr (Or.inl (Or.inr rfl))),
          hP_face _ hu (Or.inr (Or.inl (Or.inl rfl))), sub_self]
    have hftc0 : ∀ x1 ∈ Icc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ),
        ∀ x2 ∈ Icc (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ),
        (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
          df (spatialIdx4 0) (u, x0, x1, x2)) = 0 := by
      intro x1 hx1 x2 hx2
      have hcongr : ∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
            df (spatialIdx4 0) (u, x0, x1, x2) =
          ∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
            pderivE4 (spatialIdx4 0) (P (spatialIdx4 0)) (mkBoxPt4 u x0 x1 x2) := by
        refine intervalIntegral.integral_congr fun x0 hx0 => ?_
        rw [Set.uIcc_of_le ha0b0] at hx0
        dsimp only [df]; rw [boxClampPt4_eq hu hx0 hx1 hx2]
      have hint : IntervalIntegrable
          (fun x0 => pderivE4 (spatialIdx4 0) (P (spatialIdx4 0)) (mkBoxPt4 u x0 x1 x2))
          volume (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ) := by
        have hcont1 : Continuous (fun x0 => df (spatialIdx4 0) (u, x0, x1, x2)) :=
          (hdf_cont (spatialIdx4 0)).comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_id (Continuous.prodMk continuous_const continuous_const)))
        exact (hcont1.intervalIntegrable _ _).congr fun x0 hx0 => by
          have hx0' : x0 ∈ Icc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ) := by
            rw [Set.uIoc_of_le ha0b0] at hx0; exact ⟨hx0.1.le, hx0.2⟩
          dsimp only [df]; rw [boxClampPt4_eq hu hx0' hx1 hx2]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x0 => P (spatialIdx4 0) (mkBoxPt4 u x0 x1 x2))
        (fun x0 hx0 => by
          rw [Set.uIcc_of_le ha0b0] at hx0
          have hz_U := hball_sub_U (mkBoxPt4_in_closedBall_4δ hδ_pos h4δ_le hu hx0 hx1 hx2)
          exact (mkBoxPt4_hasDerivAt_coords (P (spatialIdx4 0)) u x0 x1 x2
            (hP_diff (spatialIdx4 0) _ hz_U)).2.1) hint]
      rw [hP_face _ hu (Or.inl (Or.inr rfl)),
          hP_face _ hu (Or.inl (Or.inl rfl)), sub_self]
    refine ⟨?_, ?_, ?_⟩
    · have hc_x0 : Continuous (fun p : ℝ × ℝ =>
          ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
            df (spatialIdx4 0) (u, p.1, p.2, x2)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℝ × ℝ) x2 => df (spatialIdx4 0) (u, p.1, p.2, x2))
          ((hdf_cont (spatialIdx4 0)).comp (Continuous.prodMk continuous_const
            (Continuous.prodMk (continuous_fst.comp continuous_fst)
              (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))) _ _
      rw [intervalIntegral_swap_continuous hc_x0]
      have hz1 : ∀ x1 ∈ Set.uIcc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ),
          (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
            ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
              df (spatialIdx4 0) (u, x0, x1, x2)) = 0 := by
        intro x1 hx1; rw [Set.uIcc_of_le ha1b1] at hx1
        have hc02 : Continuous (fun p : ℝ × ℝ => df (spatialIdx4 0) (u, p.1, x1, p.2)) :=
          (hdf_cont (spatialIdx4 0)).comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_fst (Continuous.prodMk continuous_const continuous_snd)))
        rw [intervalIntegral_swap_continuous hc02]
        have hz2 : ∀ x2 ∈ Set.uIcc (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ),
            (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
              df (spatialIdx4 0) (u, x0, x1, x2)) = 0 := fun x2 hx2 => by
          rw [Set.uIcc_of_le ha2b2] at hx2; exact hftc0 x1 hx1 x2 hx2
        rw [intervalIntegral.integral_congr hz2, intervalIntegral.integral_zero]
      rw [intervalIntegral.integral_congr hz1, intervalIntegral.integral_zero]
    · have hz0 : ∀ x0 ∈ Set.uIcc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ),
          (∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
            ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
              df (spatialIdx4 1) (u, x0, x1, x2)) = 0 := by
        intro x0 hx0; rw [Set.uIcc_of_le ha0b0] at hx0
        have hc12 : Continuous (fun p : ℝ × ℝ => df (spatialIdx4 1) (u, x0, p.1, p.2)) :=
          (hdf_cont (spatialIdx4 1)).comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_const (Continuous.prodMk continuous_fst continuous_snd)))
        rw [intervalIntegral_swap_continuous hc12]
        have hz2 : ∀ x2 ∈ Set.uIcc (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ),
            (∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
              df (spatialIdx4 1) (u, x0, x1, x2)) = 0 := fun x2 hx2 => by
          rw [Set.uIcc_of_le ha2b2] at hx2; exact hftc1 x0 hx0 x2 hx2
        rw [intervalIntegral.integral_congr hz2, intervalIntegral.integral_zero]
      rw [intervalIntegral.integral_congr hz0, intervalIntegral.integral_zero]
    · have hz0 : ∀ x0 ∈ Set.uIcc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ),
          (∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
            ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
              df (spatialIdx4 2) (u, x0, x1, x2)) = 0 := by
        intro x0 hx0; rw [Set.uIcc_of_le ha0b0] at hx0
        have hz1 : ∀ x1 ∈ Set.uIcc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ),
            (∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
              df (spatialIdx4 2) (u, x0, x1, x2)) = 0 := fun x1 hx1 => by
          rw [Set.uIcc_of_le ha1b1] at hx1; exact hftc2 x0 hx0 x1 hx1
        rw [intervalIntegral.integral_congr hz1, intervalIntegral.integral_zero]
      rw [intervalIntegral.integral_congr hz0, intervalIntegral.integral_zero]
  have hE_gronwall : ∀ s ∈ Icc (z_b 0 - δ) (z_b 0),
      E s - E (z_b 0 - δ) ≤ C_div * ∫ u in (z_b 0 - δ)..s, E u := by
    intro s hs
    obtain ⟨hD0_cont, hD0_swap⟩ := iteratedIntegral3_cont_and_swap (hdf_cont 0)
      (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ)
      (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ)
      (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ)
    have hftc_u :
        (∫ u in (z_b 0 - δ)..s,
          ∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
            ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
              ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
                df 0 (u, x0, x1, x2)) =
          E s - E (z_b 0 - δ) := by
      rw [hD0_swap (z_b 0 - δ) s]
      have h0_eq : ∀ x0 ∈ Set.uIcc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ),
          (∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
            ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
              ∫ u in (z_b 0 - δ)..s, df 0 (u, x0, x1, x2)) =
          (∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
            ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
              (f0 (s, x0, x1, x2) - f0 (z_b 0 - δ, x0, x1, x2))) := by
        intro x0 hx0; rw [Set.uIcc_of_le ha0b0] at hx0
        refine intervalIntegral.integral_congr fun x1 hx1 => ?_
        rw [Set.uIcc_of_le ha1b1] at hx1
        refine intervalIntegral.integral_congr fun x2 hx2 => ?_
        rw [Set.uIcc_of_le ha2b2] at hx2
        have hcongr_u : ∫ u in (z_b 0 - δ)..s, df 0 (u, x0, x1, x2) =
            ∫ u in (z_b 0 - δ)..s, pderivE4 0 (P 0) (mkBoxPt4 u x0 x1 x2) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le hs.1] at hu
          dsimp only [df]; rw [boxClampPt4_eq ⟨hu.1, le_trans hu.2 hs.2⟩ hx0 hx1 hx2]
        have hint_u : IntervalIntegrable
            (fun u => pderivE4 0 (P 0) (mkBoxPt4 u x0 x1 x2)) volume (z_b 0 - δ) s := by
          have hcu : Continuous (fun u => df 0 (u, x0, x1, x2)) :=
            (hdf_cont 0).comp (Continuous.prodMk continuous_id
              (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_const)))
          exact (hcu.intervalIntegrable _ s).congr fun u hu => by
            have hu' : u ∈ Icc (z_b 0 - δ) (z_b 0) := by
              rw [Set.uIoc_of_le hs.1] at hu; exact ⟨hu.1.le, le_trans hu.2 hs.2⟩
            dsimp only [df]; rw [boxClampPt4_eq hu' hx0 hx1 hx2]
        rw [hcongr_u, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => P 0 (mkBoxPt4 u x0 x1 x2))
          (fun u hu => by
            rw [Set.uIcc_of_le hs.1] at hu
            have hz_U := hball_sub_U (mkBoxPt4_in_closedBall_4δ hδ_pos h4δ_le ⟨hu.1, le_trans hu.2 hs.2⟩ hx0 hx1 hx2)
            exact (mkBoxPt4_hasDerivAt_coords (P 0) u x0 x1 x2 (hP_diff 0 _ hz_U)).1)
          hint_u]
        dsimp only [f0]
        rw [boxClampPt4_eq hs hx0 hx1 hx2, boxClampPt4_eq ⟨le_rfl, huab⟩ hx0 hx1 hx2]
      rw [intervalIntegral.integral_congr h0_eq]
      exact iteratedIntegral3_sub hf0_cont hf0_cont _ _ _ _ _ _ s (z_b 0 - δ)
    have hslice_le : ∀ u ∈ Icc (z_b 0 - δ) (z_b 0),
        (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
          ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
            ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
              df 0 (u, x0, x1, x2)) ≤ C_div * E u := by
      intro u hu
      obtain ⟨hz0_sp, hz1_sp, hz2_sp⟩ := hsp_int_zero u hu
      let dfSum : ℝ × ℝ × ℝ × ℝ → ℝ := fun p =>
        df 0 p + df (spatialIdx4 0) p + df (spatialIdx4 1) p + df (spatialIdx4 2) p
      have hdfSum_cont : Continuous dfSum :=
        (((hdf_cont 0).fun_add (hdf_cont (spatialIdx4 0))).fun_add (hdf_cont (spatialIdx4 1))).fun_add
          (hdf_cont (spatialIdx4 2))
      have hsum_eq :
          (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
            ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
              ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
                dfSum (u, x0, x1, x2)) =
          (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
            ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
              ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
                df 0 (u, x0, x1, x2)) := by
        dsimp only [dfSum]
        rw [iteratedIntegral3_add (((hdf_cont 0).fun_add (hdf_cont (spatialIdx4 0))).fun_add (hdf_cont (spatialIdx4 1)))
              (hdf_cont (spatialIdx4 2)),
            iteratedIntegral3_add ((hdf_cont 0).fun_add (hdf_cont (spatialIdx4 0))) (hdf_cont (spatialIdx4 1)),
            iteratedIntegral3_add (hdf_cont 0) (hdf_cont (spatialIdx4 0)),
            hz0_sp, hz1_sp, hz2_sp]
        ring
      rw [← hsum_eq]
      have hpt_le : ∀ x0 x1 x2 : ℝ, dfSum (u, x0, x1, x2) ≤ (fun p => C_div * f0 p) (u, x0, x1, x2) := by
        intro x0 x1 x2
        have hu_box : (boxClampPt4 z_b δ u x0 x1 x2) 0 ∈ Icc (z_b 0 - δ) (z_b 0) := by
          have h0 := (mkBoxPt4_coords
            (boxClamp1 (z_b 0 - δ) (z_b 0) u)
            (boxClamp1 (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ) x0)
            (boxClamp1 (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ) x1)
            (boxClamp1 (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ) x2)).1
          change (boxClampPt4 z_b δ u x0 x1 x2) 0 = boxClamp1 (z_b 0 - δ) (z_b 0) u at h0
          rw [h0, boxClamp1_eq hu]; exact hu
        exact hP_div (boxClampPt4 z_b δ u x0 x1 x2)
          (boxClampPt4_in_closedBall hδ_pos h4δ_le u x0 x1 x2) hu_box
      have hm0 := iteratedIntegral3_mono hdfSum_cont (hf0_cont.const_mul C_div)
        ha0b0 ha1b1 ha2b2 u hpt_le
      have hpull_C :
          (∫ x0 in (spatialPart4 z_b 0 - 2 * δ)..(spatialPart4 z_b 0 + 2 * δ),
            ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
              ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
                C_div * f0 (u, x0, x1, x2)) = C_div * E u := by
        dsimp only [E]
        simp_rw [intervalIntegral.integral_const_mul]
      rwa [hpull_C] at hm0
    rw [← hftc_u, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs.1
      (hD0_cont.intervalIntegrable (μ := volume) _ s)
      ((continuous_const.mul hE_cont).intervalIntegrable (μ := volume) _ s)
      fun u hu => hslice_le u ⟨hu.1, le_trans hu.2 hs.2⟩
  -- Lower bound `0 < E (z_b 0)` by continuity of `P 0` at `z_b`!
  have hf0_nn : ∀ u x0 x1 x2 : ℝ, 0 ≤ f0 (u, x0, x1, x2) := fun u x0 x1 x2 =>
    hP0_nn _ (boxClampPt4_in_closedBall hδ_pos h4δ_le u x0 x1 x2)
  have hE_nn : ∀ u : ℝ, 0 ≤ E u := fun u =>
    intervalIntegral.integral_nonneg ha0b0 fun x0 _ =>
      intervalIntegral.integral_nonneg ha1b1 fun x1 _ =>
        intervalIntegral.integral_nonneg ha2b2 fun x2 _ => hf0_nn u x0 x1 x2
  have hEub_pos : 0 < E (z_b 0) := by
    have hP0_cont_at : ContinuousAt (P 0) z_b :=
      (hP_cd 0).continuousOn.continuousAt (hU_open.mem_nhds hzb_U)
    obtain ⟨r_0, hr0_pos, hr0_sub⟩ := Metric.continuousAt_iff.mp hP0_cont_at
      ((1 / 2 : ℝ) * P 0 z_b) (by positivity)
    let r_tip : ℝ := min (r_0 / 4) δ
    have hrtip_pos : 0 < r_tip := lt_min (by positivity) hδ_pos
    have hrtip_le_r0 : r_tip ≤ r_0 / 4 := min_le_left _ _
    have hrtip_le_δ : r_tip ≤ δ := min_le_right _ _
    have htip_lb : ∀ x0 ∈ Icc (spatialPart4 z_b 0 - r_tip) (spatialPart4 z_b 0 + r_tip),
        ∀ x1 ∈ Icc (spatialPart4 z_b 1 - r_tip) (spatialPart4 z_b 1 + r_tip),
        ∀ x2 ∈ Icc (spatialPart4 z_b 2 - r_tip) (spatialPart4 z_b 2 + r_tip),
        (1 / 2 : ℝ) * P 0 z_b ≤ f0 (z_b 0, x0, x1, x2) := by
      intro x0 hx0 x1 hx1 x2 hx2
      have hx0_ab : x0 ∈ Icc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ) :=
        ⟨by linarith only [hx0.1, hrtip_le_δ, hδ_pos], by linarith only [hx0.2, hrtip_le_δ, hδ_pos]⟩
      have hx1_ab : x1 ∈ Icc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ) :=
        ⟨by linarith only [hx1.1, hrtip_le_δ, hδ_pos], by linarith only [hx1.2, hrtip_le_δ, hδ_pos]⟩
      have hx2_ab : x2 ∈ Icc (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ) :=
        ⟨by linarith only [hx2.1, hrtip_le_δ, hδ_pos], by linarith only [hx2.2, hrtip_le_δ, hδ_pos]⟩
      dsimp only [f0]
      rw [boxClampPt4_eq ⟨huab, le_rfl⟩ hx0_ab hx1_ab hx2_ab]
      obtain ⟨c0, _, _, _, c1, c2, c3⟩ := mkBoxPt4_coords (z_b 0) x0 x1 x2
      have zb1 : z_b 1 = spatialPart4 z_b 0 := rfl
      have zb2 : z_b 2 = spatialPart4 z_b 1 := rfl
      have zb3 : z_b 3 = spatialPart4 z_b 2 := rfl
      have hdist_r0 : dist (mkBoxPt4 (z_b 0) x0 x1 x2) z_b < r_0 := by
        rw [dist_eq_norm]
        have hsq : ‖mkBoxPt4 (z_b 0) x0 x1 x2 - z_b‖ ^ 2 =
            (x0 - spatialPart4 z_b 0) ^ 2 + (x1 - spatialPart4 z_b 1) ^ 2 +
            (x2 - spatialPart4 z_b 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, c0, c1, c2, c3, zb1, zb2, zb3, sub_self,
            Real.norm_eq_abs, sq_abs]
          ring
        have q0 : (x0 - spatialPart4 z_b 0) ^ 2 ≤ r_tip ^ 2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) hrtip_pos.le).mpr
            (abs_le.mpr ⟨by linarith only [hx0.1], by linarith only [hx0.2]⟩)
        have q1 : (x1 - spatialPart4 z_b 1) ^ 2 ≤ r_tip ^ 2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) hrtip_pos.le).mpr
            (abs_le.mpr ⟨by linarith only [hx1.1], by linarith only [hx1.2]⟩)
        have q2 : (x2 - spatialPart4 z_b 2) ^ 2 ≤ r_tip ^ 2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) hrtip_pos.le).mpr
            (abs_le.mpr ⟨by linarith only [hx2.1], by linarith only [hx2.2]⟩)
        have h4r : 4 * r_tip ≤ r_0 := by linarith only [hrtip_le_r0]
        have h16r_sq : (4 * r_tip) ^ 2 ≤ r_0 ^ 2 :=
          (sq_le_sq₀ (by positivity) hr0_pos.le).mpr h4r
        have h3_lt_16 : 3 * r_tip ^ 2 < (4 * r_tip) ^ 2 := by
          have hr2 : 0 < r_tip ^ 2 := sq_pos_of_pos hrtip_pos
          have heq : (4 * r_tip) ^ 2 = 16 * r_tip ^ 2 := by ring
          linarith only [hr2, heq]
        have hlt_sq : ‖mkBoxPt4 (z_b 0) x0 x1 x2 - z_b‖ ^ 2 < r_0 ^ 2 := by
          linarith only [hsq, q0, q1, q2, h3_lt_16, h16r_sq]
        exact (sq_lt_sq₀ (norm_nonneg _) hr0_pos.le).mp hlt_sq
      have hd := hr0_sub hdist_r0
      rw [Real.dist_eq, abs_lt] at hd
      linarith only [hd.1]
    have hc_ub : Continuous (fun p : (ℝ × ℝ) × ℝ => f0 (z_b 0, p.1.1, p.1.2, p.2)) :=
      hf0_cont.comp (Continuous.prodMk continuous_const
        (Continuous.prodMk (continuous_fst.comp continuous_fst)
          (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
    have hi_ub1 : Continuous (fun p : ℝ × ℝ =>
        ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ), f0 (z_b 0, p.1, p.2, x2)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) x2 => f0 (z_b 0, p.1, p.2, x2)) hc_ub _ _
    have hi_ub0 : Continuous (fun x0 =>
        ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
          ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ), f0 (z_b 0, x0, x1, x2)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x0 x1 => ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
          f0 (z_b 0, x0, x1, x2)) hi_ub1 _ _
    have hc0d0 : spatialPart4 z_b 0 - r_tip ≤ spatialPart4 z_b 0 + r_tip := by linarith only [hrtip_pos]
    have hc1d1 : spatialPart4 z_b 1 - r_tip ≤ spatialPart4 z_b 1 + r_tip := by linarith only [hrtip_pos]
    have hc2d2 : spatialPart4 z_b 2 - r_tip ≤ spatialPart4 z_b 2 + r_tip := by linarith only [hrtip_pos]
    have hstep0 :
        (∫ x0 in (spatialPart4 z_b 0 - r_tip)..(spatialPart4 z_b 0 + r_tip),
          ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
            ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ), f0 (z_b 0, x0, x1, x2)) ≤
        E (z_b 0) :=
      intervalIntegral_subinterval_le_of_nonneg hi_ub0
        (by linarith only [hrtip_le_δ, hδ_pos]) hc0d0 (by linarith only [hrtip_le_δ, hδ_pos])
        fun x0 _ => intervalIntegral.integral_nonneg ha1b1 fun x1 _ =>
          intervalIntegral.integral_nonneg ha2b2 fun x2 _ => hf0_nn (z_b 0) x0 x1 x2
    have hstep1 : ∀ x0 ∈ Icc (spatialPart4 z_b 0 - r_tip) (spatialPart4 z_b 0 + r_tip),
        (2 * r_tip) * ((2 * r_tip) * ((1 / 2 : ℝ) * P 0 z_b)) ≤
          ∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
            ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ), f0 (z_b 0, x0, x1, x2) := by
      intro x0 hx0
      have hsub1_le := intervalIntegral_subinterval_le_of_nonneg
        (hi_ub1.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => x0) continuous_id))
        (A := spatialPart4 z_b 1 - 2 * δ) (a := spatialPart4 z_b 1 - r_tip)
        (b := spatialPart4 z_b 1 + r_tip) (B := spatialPart4 z_b 1 + 2 * δ)
        (by linarith only [hrtip_le_δ, hδ_pos]) hc1d1 (by linarith only [hrtip_le_δ, hδ_pos])
        fun x1 _ => intervalIntegral.integral_nonneg ha2b2 fun x2 _ => hf0_nn (z_b 0) x0 x1 x2
      have hstep2 : ∀ x1 ∈ Icc (spatialPart4 z_b 1 - r_tip) (spatialPart4 z_b 1 + r_tip),
          (2 * r_tip) * ((1 / 2 : ℝ) * P 0 z_b) ≤
            ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ), f0 (z_b 0, x0, x1, x2) := by
        intro x1 hx1
        have hsub2_le := intervalIntegral_subinterval_le_of_nonneg
          (hc_ub.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => (x0, x1)) continuous_id))
          (A := spatialPart4 z_b 2 - 2 * δ) (a := spatialPart4 z_b 2 - r_tip)
          (b := spatialPart4 z_b 2 + r_tip) (B := spatialPart4 z_b 2 + 2 * δ)
          (by linarith only [hrtip_le_δ, hδ_pos]) hc2d2 (by linarith only [hrtip_le_δ, hδ_pos])
          fun x2 _ => hf0_nn (z_b 0) x0 x1 x2
        have hm := intervalIntegral.integral_mono_on hc2d2
          (intervalIntegrable_const (μ := volume))
          ((hc_ub.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => (x0, x1)) continuous_id)).intervalIntegrable (μ := volume) _ _)
          fun x2 hx2 => htip_lb x0 hx0 x1 hx1 x2 hx2
        have hc_int : (∫ _x2 in (spatialPart4 z_b 2 - r_tip)..(spatialPart4 z_b 2 + r_tip),
            (1 / 2 : ℝ) * P 0 z_b) = (2 * r_tip) * ((1 / 2 : ℝ) * P 0 z_b) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        exact le_trans (le_of_eq hc_int.symm) (le_trans hm hsub2_le)
      have hm := intervalIntegral.integral_mono_on hc1d1
        (intervalIntegrable_const (μ := volume))
        ((hi_ub1.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ => x0) continuous_id)).intervalIntegrable (μ := volume) _ _)
        fun x1 hx1 => hstep2 x1 hx1
      have hc_int : (∫ _x1 in (spatialPart4 z_b 1 - r_tip)..(spatialPart4 z_b 1 + r_tip),
          (2 * r_tip) * ((1 / 2 : ℝ) * P 0 z_b)) =
          (2 * r_tip) * ((2 * r_tip) * ((1 / 2 : ℝ) * P 0 z_b)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      exact le_trans (le_of_eq hc_int.symm) (le_trans hm hsub1_le)
    have hm := intervalIntegral.integral_mono_on hc0d0
      (intervalIntegrable_const (μ := volume))
      (hi_ub0.intervalIntegrable (μ := volume) _ _)
      fun x0 hx0 => hstep1 x0 hx0
    have hc_int : (∫ _x0 in (spatialPart4 z_b 0 - r_tip)..(spatialPart4 z_b 0 + r_tip),
        (2 * r_tip) * ((2 * r_tip) * ((1 / 2 : ℝ) * P 0 z_b))) =
        (2 * r_tip) * ((2 * r_tip) * ((2 * r_tip) * ((1 / 2 : ℝ) * P 0 z_b))) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hpos_lb : 0 < (2 * r_tip) * ((2 * r_tip) * ((2 * r_tip) * ((1 / 2 : ℝ) * P 0 z_b))) := by
      positivity
    exact lt_of_lt_of_le hpos_lb (le_trans (le_of_eq hc_int.symm) (le_trans hm hstep0))
  by_contra hno_xa
  push Not at hno_xa
  have hEua_zero : E (z_b 0 - δ) = 0 := by
    have hf0_ua : ∀ x0 ∈ Set.uIcc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ),
        ∀ x1 ∈ Set.uIcc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ),
        ∀ x2 ∈ Set.uIcc (spatialPart4 z_b 2 - 2 * δ) (spatialPart4 z_b 2 + 2 * δ),
        f0 (z_b 0 - δ, x0, x1, x2) = 0 := by
      intro x0 hx0 x1 hx1 x2 hx2
      rw [Set.uIcc_of_le ha0b0] at hx0
      rw [Set.uIcc_of_le ha1b1] at hx1
      rw [Set.uIcc_of_le ha2b2] at hx2
      dsimp only [f0]
      rw [boxClampPt4_eq ⟨le_rfl, huab⟩ hx0 hx1 hx2]
      have hle0 := hno_xa (mkVec3 x0 x1 x2)
      have hge0 := hP0_nn _ (mkBoxPt4_in_closedBall_4δ hδ_pos h4δ_le ⟨le_rfl, huab⟩ hx0 hx1 hx2)
      exact le_antisymm hle0 hge0
    dsimp only [E]
    have hz0 : ∀ x0 ∈ Set.uIcc (spatialPart4 z_b 0 - 2 * δ) (spatialPart4 z_b 0 + 2 * δ),
        (∫ x1 in (spatialPart4 z_b 1 - 2 * δ)..(spatialPart4 z_b 1 + 2 * δ),
          ∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
            f0 (z_b 0 - δ, x0, x1, x2)) = 0 := by
      intro x0 hx0
      have hz1 : ∀ x1 ∈ Set.uIcc (spatialPart4 z_b 1 - 2 * δ) (spatialPart4 z_b 1 + 2 * δ),
          (∫ x2 in (spatialPart4 z_b 2 - 2 * δ)..(spatialPart4 z_b 2 + 2 * δ),
            f0 (z_b 0 - δ, x0, x1, x2)) = 0 := by
        intro x1 hx1
        rw [intervalIntegral.integral_congr (hf0_ua x0 hx0 x1 hx1), intervalIntegral.integral_zero]
      rw [intervalIntegral.integral_congr hz1, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_congr hz0, intervalIntegral.integral_zero]
  obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨z_b 0, ⟨huab, le_rfl⟩⟩ hE_cont.continuousOn
  have hE_le_max : ∀ u ∈ Icc (z_b 0 - δ) (z_b 0), E u ≤ E s_max :=
    fun u hu => isMaxOn_iff.mp hs_max u hu
  have hgr := hE_gronwall s_max hs_max_mem
  rw [hEua_zero, sub_zero] at hgr
  have hint_le : (∫ u in (z_b 0 - δ)..s_max, E u) ≤ (s_max - (z_b 0 - δ)) * E s_max := by
    have hm := intervalIntegral.integral_mono_on hs_max_mem.1
      (hE_cont.intervalIntegrable (μ := volume) _ s_max)
      (intervalIntegrable_const (μ := volume))
      fun u hu => hE_le_max u ⟨hu.1, le_trans hu.2 hs_max_mem.2⟩
    have hc : (∫ _u in (z_b 0 - δ)..s_max, E s_max) = (s_max - (z_b 0 - δ)) * E s_max := by simp
    linarith
  have hlen_le : s_max - (z_b 0 - δ) ≤ δ := by linarith [hs_max_mem.2]
  have hEsmax_nn : 0 ≤ E s_max := hE_nn s_max
  have hCδ_le : C_div * δ ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_left hδ_C hC_pos.le
    have heq : C_div * (1 / (2 * C_div)) = 1 / 2 := by field_simp [hC_pos.ne']
    rwa [heq] at hm
  have hhalf : E s_max ≤ (1 / 2 : ℝ) * E s_max := by
    calc E s_max ≤ C_div * ∫ u in (z_b 0 - δ)..s_max, E u := hgr
      _ ≤ C_div * ((s_max - (z_b 0 - δ)) * E s_max) := mul_le_mul_of_nonneg_left hint_le hC_pos.le
      _ ≤ C_div * (δ * E s_max) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen_le hEsmax_nn) hC_pos.le
      _ = (C_div * δ) * E s_max := by ring
      _ ≤ (1 / 2 : ℝ) * E s_max := mul_le_mul_of_nonneg_right hCδ_le hEsmax_nn
  have hEub_le : E (z_b 0) ≤ E s_max := hE_le_max (z_b 0) ⟨huab, le_rfl⟩
  linarith only [hEub_pos, hEub_le, hhalf]

/-- **Single-Step Backward Frozen-Cone Propagation (`single_step_backward_frozen_cone_pos`)**:
If `z_b ∈ K_mid` has `0 < J z_b 0`, then for any step `0 < δ ≤ min (δ_W / 16) (1 / (2 * C_div))`
and aperture `100 * (M_dg + 1) * δ ≤ η ≤ 1 / 4`, there exists `x_a : Vec3` on the backward slice
`u_a = z_b 0 - δ` inside the frozen `H_b`-cone `frozenConeQuad H_b x_b x_a ≤ (1 + η)² δ²`
with `0 < J (mkSpacetimePt4 (z_b 0 - δ) x_a) 0`. -/
private lemma single_step_backward_frozen_cone_pos
    {W_ext U_box K_inner : Set SpacetimePt4} {δ_W M_dg C_div : ℝ}
    (hU_open : IsOpen U_box)
    (hKi_sub_U : K_inner ⊆ U_box) (hU_sub_W : U_box ⊆ W_ext)
    (hM_dg_nn : 0 ≤ M_dg) (hC_div_pos : 0 < C_div)
    {g₁ : Sym2Field4}
    (hg₁_lor : IsLorentzianMetric4 g₁ W_ext)
    (hg₁_sync : ∀ z ∈ W_ext, g₁ z 0 0 = -1 ∧
      ∀ i : Fin 3, g₁ z 0 (spatialIdx4 i) = 0 ∧ g₁ z (spatialIdx4 i) 0 = 0)
    (hg₁_near : ∀ z ∈ W_ext, matL1Norm4 (g₁ z - etaMat4) ≤ 1 / 100)
    {J : SpacetimePt4 → Fin 4 → ℝ}
    (hJ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => J z μ) U_box)
    (hJ_causal : ∀ z ∈ U_box, IsFutureCausalRel4 g₁ z syncUnitE0 (J z))
    (hJ_div : ∀ z ∈ K_inner, |∑ μ : Fin 4, pderivE4 μ (fun q => J q μ) z| ≤ C_div * J z 0)
    {z_b : SpacetimePt4}
    (hball_sub_Ki : Metric.closedBall z_b (δ_W / 4) ⊆ K_inner)
    (hlip_zb : ∀ w₁ ∈ Metric.closedBall z_b (δ_W / 4), ∀ w₂ ∈ Metric.closedBall z_b (δ_W / 4),
      ∀ i j : Fin 3,
        |admSpatialBlock4 g₁ w₁ i j - admSpatialBlock4 g₁ w₂ i j| ≤ M_dg * ‖w₁ - w₂‖)
    (hJzb_pos : 0 < J z_b 0)
    {δ η : ℝ} (hδ_pos : 0 < δ) (hδ_le_W : δ ≤ δ_W / 16) (hδ_le_C : δ ≤ 1 / (2 * C_div))
    (hη_lo : 100 * (M_dg + 1) * δ ≤ η) (hη_hi : η ≤ 1 / 4) :
    ∃ x_a : Vec3,
      frozenConeQuad (admSpatialBlock4 g₁ z_b) (spatialPart4 z_b) x_a ≤ (1 + η) ^ 2 * δ ^ 2 ∧
      0 < J (mkSpacetimePt4 (z_b 0 - δ) x_a) 0 := by
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  have hzb_Ki : z_b ∈ K_inner :=
    hball_sub_Ki (by rw [Metric.mem_closedBall, dist_self]; linarith)
  have hzb_U : z_b ∈ U_box := hKi_sub_U hzb_Ki
  have hzb_W : z_b ∈ W_ext := hU_sub_W hzb_U
  have hHb_sym : (admSpatialBlock4 g₁ z_b).IsSymm := by
    ext i j
    exact congrFun (congrFun (hg₁_lor.symm z_b hzb_W).eq (spatialIdx4 i)) (spatialIdx4 j)
  have hnear_b := sync_near_mink_spatial_bounds (hg₁_sync z_b hzb_W) (hg₁_near z_b hzb_W)
  have hJ0_nn : ∀ z ∈ U_box, 0 ≤ J z 0 := by
    intro z hz
    have h2 := (hJ_causal z hz).2
    have hpair : dotProduct (J z) ((g₁ z).mulVec syncUnitE0) = - J z 0 := by
      have hs := hg₁_sync z (hU_sub_W hz)
      have h10 := (hs.2 0).2; change g₁ z 1 0 = 0 at h10
      have h20 := (hs.2 1).2; change g₁ z 2 0 = 0 at h20
      have h30 := (hs.2 2).2; change g₁ z 3 0 = 0 at h30
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, syncUnitE0, hs.1, h10, h20, h30]
    linarith
  let κ : ℝ := ((η / 2) * δ) ^ 2 / 2
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  obtain ⟨hχ_cd, hχ_01, hχ_zero, hχ_one, _⟩ :=
    frozenConeCutoff_props (admSpatialBlock4 g₁ z_b) hHb_sym (z_b 0) δ η κ (spatialPart4 z_b)
  have hP_face : ∀ (μ : Fin 4) {u x0 x1 x2 : ℝ},
      u ∈ Icc (z_b 0 - δ) (z_b 0) →
      ((x0 = spatialPart4 z_b 0 - 2 * δ ∨ x0 = spatialPart4 z_b 0 + 2 * δ) ∨
       (x1 = spatialPart4 z_b 1 - 2 * δ ∨ x1 = spatialPart4 z_b 1 + 2 * δ) ∨
       (x2 = spatialPart4 z_b 2 - 2 * δ ∨ x2 = spatialPart4 z_b 2 + 2 * δ)) →
      (frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b)
        (mkBoxPt4 u x0 x1 x2) * J (mkBoxPt4 u x0 x1 x2) μ) = 0 := by
    intro μ u x0 x1 x2 hu hface
    obtain ⟨c0, s0, s1, s2, _, _, _⟩ := mkBoxPt4_coords u x0 x1 x2
    have hR_le : frozenConeRadius (z_b 0) δ η ((mkBoxPt4 u x0 x1 x2) 0) ≤ (5 / 4) * δ := by
      rw [c0]; unfold frozenConeRadius
      nlinarith [hu.1, hu.2, hδ_pos, hη_pos, hη_hi]
    have hR_nn : 0 ≤ frozenConeRadius (z_b 0) δ η ((mkBoxPt4 u x0 x1 x2) 0) := by
      rw [c0]; unfold frozenConeRadius
      nlinarith [hu.1, hu.2, hδ_pos, hη_pos]
    have hnorm_ge : 4 * δ ^ 2 ≤ ‖spatialPart4 (mkBoxPt4 u x0 x1 x2) - spatialPart4 z_b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, s0, s1, s2, Real.norm_eq_abs, sq_abs]
      rcases hface with (h0 | h0) | (h1 | h1) | (h2 | h2)
      · rw [h0]; nlinarith [sq_nonneg (x1 - spatialPart4 z_b 1), sq_nonneg (x2 - spatialPart4 z_b 2)]
      · rw [h0]; nlinarith [sq_nonneg (x1 - spatialPart4 z_b 1), sq_nonneg (x2 - spatialPart4 z_b 2)]
      · rw [h1]; nlinarith [sq_nonneg (x0 - spatialPart4 z_b 0), sq_nonneg (x2 - spatialPart4 z_b 2)]
      · rw [h1]; nlinarith [sq_nonneg (x0 - spatialPart4 z_b 0), sq_nonneg (x2 - spatialPart4 z_b 2)]
      · rw [h2]; nlinarith [sq_nonneg (x0 - spatialPart4 z_b 0), sq_nonneg (x1 - spatialPart4 z_b 1)]
      · rw [h2]; nlinarith [sq_nonneg (x0 - spatialPart4 z_b 0), sq_nonneg (x1 - spatialPart4 z_b 1)]
    have hQ_ge : (99 / 100 : ℝ) * (4 * δ ^ 2) ≤
        frozenConeQuad (admSpatialBlock4 g₁ z_b) (spatialPart4 z_b)
          (spatialPart4 (mkBoxPt4 u x0 x1 x2)) := by
      have hqb := (hnear_b.2.1 (spatialPart4 (mkBoxPt4 u x0 x1 x2) - spatialPart4 z_b)).1
      change (99 / 100 : ℝ) * ‖spatialPart4 (mkBoxPt4 u x0 x1 x2) - spatialPart4 z_b‖ ^ 2 ≤
        frozenConeQuad (admSpatialBlock4 g₁ z_b) (spatialPart4 z_b)
          (spatialPart4 (mkBoxPt4 u x0 x1 x2)) at hqb
      nlinarith
    have hR_sq_le : (frozenConeRadius (z_b 0) δ η ((mkBoxPt4 u x0 x1 x2) 0)) ^ 2 ≤ ((5 / 4) * δ) ^ 2 :=
      (sq_le_sq₀ hR_nn (by positivity)).mpr hR_le
    have hχ0 := hχ_zero hκ_pos (mkBoxPt4 u x0 x1 x2) (by nlinarith)
    rw [hχ0, zero_mul]
  have hP_div : ∀ z ∈ Metric.closedBall z_b (δ_W / 4),
      z 0 ∈ Icc (z_b 0 - δ) (z_b 0) →
      pderivE4 0 (fun q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q 0) z +
        pderivE4 (spatialIdx4 0) (fun q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q (spatialIdx4 0)) z +
        pderivE4 (spatialIdx4 1) (fun q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q (spatialIdx4 1)) z +
        pderivE4 (spatialIdx4 2) (fun q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q (spatialIdx4 2)) z ≤
      C_div * (frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) z * J z 0) := by
    intro z hz_ball hu_z
    have hz_Ki : z ∈ K_inner := hball_sub_Ki hz_ball
    have hz_U : z ∈ U_box := hKi_sub_U hz_Ki
    have hχ_d : DifferentiableAt ℝ
        (frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b)) z :=
      hχ_cd.differentiable (by simp) z
    have hJ_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => J q μ) z :=
      fun μ => ((hJ_cd μ).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by simp)
    have hleib : ∀ μ : Fin 4,
        pderivE4 μ (fun q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q μ) z =
          pderivE4 μ (frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b)) z * J z μ +
          frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) z *
            pderivE4 μ (fun q => J q μ) z :=
      fun μ => pderivE4_mul hχ_d (hJ_d μ) μ
    have hsum4 :
        pderivE4 0 (fun q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q 0) z +
          pderivE4 (spatialIdx4 0) (fun q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q (spatialIdx4 0)) z +
          pderivE4 (spatialIdx4 1) (fun q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q (spatialIdx4 1)) z +
          pderivE4 (spatialIdx4 2) (fun q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q (spatialIdx4 2)) z =
        frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) z *
          (∑ μ : Fin 4, pderivE4 μ (fun q => J q μ) z) -
          ∑ μ : Fin 4, (- pderivE4 μ (frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b)) z) * J z μ := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have hl0 := hleib 0
      have hl1 := hleib (spatialIdx4 0)
      have hl2 := hleib (spatialIdx4 1)
      have hl3 := hleib (spatialIdx4 2)
      rw [hl0, hl1, hl2, hl3]
      have s0 : spatialIdx4 0 = 1 := rfl
      have s1 : spatialIdx4 1 = 2 := rfl
      have s2 : spatialIdx4 2 = 3 := rfl
      rw [s0, s1, s2]; ring
    rw [hsum4]
    have hgrad_nn : 0 ≤ ∑ μ : Fin 4,
        (- pderivE4 μ (frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b)) z) * J z μ :=
      frozen_cone_grad_pairing_nonneg (fun h => hU_sub_W h) hM_dg_nn hg₁_lor hg₁_sync hg₁_near
        hzb_U hlip_zb hδ_pos hδ_le_W hη_lo hη_hi hκ_pos hJ_causal hz_U hu_z
    have hdiv_z : ∑ μ : Fin 4, pderivE4 μ (fun q => J q μ) z ≤ C_div * J z 0 :=
      le_trans (le_abs_self _) (hJ_div z hz_Ki)
    have hχ_nn : 0 ≤ frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) z :=
      (hχ_01 z).1
    have hmul_le := mul_le_mul_of_nonneg_left hdiv_z hχ_nn
    linarith
  have hχ_zb_one :
      frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) z_b = 1 := by
    apply hχ_one hκ_pos z_b
    have hQ0 : frozenConeQuad (admSpatialBlock4 g₁ z_b) (spatialPart4 z_b) (spatialPart4 z_b) = 0 := by
      unfold frozenConeQuad; simp
    have hR0 : frozenConeRadius (z_b 0) δ η (z_b 0) = (η / 2) * δ := by
      unfold frozenConeRadius; ring
    rw [hQ0, hR0]; dsimp only [κ]; linarith [sq_nonneg ((η / 2) * δ)]
  obtain ⟨x_a, hP0_xa_pos⟩ := box_divergence_energy_gronwall hU_open hδ_pos
    (show 4 * δ ≤ δ_W / 4 by linarith) (Subset.trans hball_sub_Ki hKi_sub_U)
    (P := fun μ q => frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b) q * J q μ)
    (fun μ => hχ_cd.contDiffOn.mul (hJ_cd μ))
    (fun z hz => mul_nonneg (hχ_01 z).1 (hJ0_nn z (hKi_sub_U (hball_sub_Ki hz))))
    hP_face hP_div hC_div_pos hδ_le_C
    (by rw [hχ_zb_one, one_mul]; exact hJzb_pos)
  dsimp only at hP0_xa_pos
  -- From `0 < χ(u_a, x_a) * J(u_a, x_a) 0`, deduce BOTH `Q_b(x_a - x_b) ≤ (1 + η)^2 * δ^2` and `0 < J(u_a, x_a) 0`!
  refine ⟨x_a, ?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    have hR_ua : frozenConeRadius (z_b 0) δ η ((mkSpacetimePt4 (z_b 0 - δ) x_a) 0) = (1 + η) * δ := by
      have h0 : (mkSpacetimePt4 (z_b 0 - δ) x_a) 0 = z_b 0 - δ := rfl
      rw [h0]; unfold frozenConeRadius; ring
    have hsp_xa : spatialPart4 (mkSpacetimePt4 (z_b 0 - δ) x_a) = x_a := by
      ext i; fin_cases i <;> rfl
    have hχ0 : frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b)
        (mkSpacetimePt4 (z_b 0 - δ) x_a) = 0 := by
      apply hχ_zero hκ_pos
      rw [hR_ua, hsp_xa]; nlinarith
    rw [hχ0, zero_mul] at hP0_xa_pos
    exact lt_irrefl 0 hP0_xa_pos
  · by_contra hle0
    push Not at hle0
    have hχ_nn := (hχ_01 (mkSpacetimePt4 (z_b 0 - δ) x_a)).1
    have hnp : frozenConeCutoff (admSpatialBlock4 g₁ z_b) (z_b 0) δ η κ (spatialPart4 z_b)
        (mkSpacetimePt4 (z_b 0 - δ) x_a) * J (mkSpacetimePt4 (z_b 0 - δ) x_a) 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hχ_nn hle0
    linarith

private def polyBackRamp (b δ u : ℝ) : ℝ :=
  max 0 (min 1 ((b - u) / δ))

private lemma polyBackRamp_props {b δ : ℝ} (hδ : 0 < δ) :
    (∀ u : ℝ, b ≤ u → polyBackRamp b δ u = 0) ∧
    (∀ u : ℝ, u ≤ b - δ → polyBackRamp b δ u = 1) ∧
    (∀ u ∈ Icc (b - δ) b, polyBackRamp b δ u = (b - u) / δ) ∧
    (∀ u v : ℝ, |polyBackRamp b δ u - polyBackRamp b δ v| ≤ |u - v| / δ) := by
  have hclamp_lip : ∀ A B : ℝ, |max 0 (min 1 A) - max 0 (min 1 B)| ≤ |A - B| := by
    intro A B
    have hmin : |min 1 A - min 1 B| ≤ |A - B| := by
      rcases le_total 1 A with hA | hA <;> rcases le_total 1 B with hB | hB
      · simp [min_eq_left hA, min_eq_left hB]
      · rw [min_eq_left hA, min_eq_right hB, abs_le]
        constructor <;> linarith [le_abs_self (A - B), neg_le_abs (A - B)]
      · rw [min_eq_right hA, min_eq_left hB, abs_le]
        constructor <;> linarith [le_abs_self (A - B), neg_le_abs (A - B)]
      · simp [min_eq_right hA, min_eq_right hB]
    let A' := min 1 A
    let B' := min 1 B
    have hmax : |max 0 A' - max 0 B'| ≤ |A' - B'| := by
      rcases le_total 0 A' with hA | hA <;> rcases le_total 0 B' with hB | hB
      · simp [max_eq_right hA, max_eq_right hB]
      · rw [max_eq_right hA, max_eq_left hB, abs_le]
        constructor <;> linarith [le_abs_self (A' - B'), neg_le_abs (A' - B')]
      · rw [max_eq_left hA, max_eq_right hB, abs_le]
        constructor <;> linarith [le_abs_self (A' - B'), neg_le_abs (A' - B')]
      · simp [max_eq_left hA, max_eq_left hB]
    exact le_trans hmax hmin
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    have hle0 : (b - u) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [polyBackRamp, min_eq_right (le_trans hle0 zero_le_one), max_eq_left hle0]
  · intro u hu
    have hge1 : 1 ≤ (b - u) / δ := (le_div_iff₀ hδ).mpr (by linarith)
    rw [polyBackRamp, min_eq_left hge1, max_eq_right zero_le_one]
  · intro u hu
    have hge0 : 0 ≤ (b - u) / δ := div_nonneg (by linarith [hu.2]) hδ.le
    have hle1 : (b - u) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [hu.1])
    rw [polyBackRamp, min_eq_right hle1, max_eq_right hge0]
  · intro u v
    unfold polyBackRamp
    have h1 := hclamp_lip ((b - u) / δ) ((b - v) / δ)
    have h2 : |(b - u) / δ - (b - v) / δ| = |u - v| / δ := by
      have hsub : (b - u) / δ - (b - v) / δ = (v - u) / δ := by ring
      rw [hsub, abs_div, abs_of_pos hδ, abs_sub_comm]
    rwa [h2] at h1

private def polyBackCurve (u₂ δ : ℝ) (x : ℕ → Vec3) : ℕ → ℝ → Vec3
  | 0 => fun _ => x 0
  | n + 1 => fun u =>
      polyBackCurve u₂ δ x n u +
        polyBackRamp (u₂ - (n : ℝ) * δ) δ u • (x (n + 1) - x n)

private lemma polyBackCurve_props {u₂ δ : ℝ} (hδ : 0 < δ) (x : ℕ → Vec3) :
    ∀ n : ℕ, (∀ j < n, ‖x (j + 1) - x j‖ ≤ 2 * δ) →
      (∀ u : ℝ, u₂ ≤ u → polyBackCurve u₂ δ x n u = x 0) ∧
      (∀ u : ℝ, u ≤ u₂ - (n : ℝ) * δ → polyBackCurve u₂ δ x n u = x n) ∧
      (∀ u v : ℝ, ‖polyBackCurve u₂ δ x n u - polyBackCurve u₂ δ x n v‖ ≤ 2 * |u - v|) ∧
      (∀ u ∈ Icc (u₂ - (n : ℝ) * δ) u₂,
        (u = u₂ ∧ polyBackCurve u₂ δ x n u = x 0) ∨
        ∃ j < n, u ∈ Icc (u₂ - ((j : ℝ) + 1) * δ) (u₂ - (j : ℝ) * δ) ∧
          polyBackCurve u₂ δ x n u =
            x j + ((u₂ - (j : ℝ) * δ - u) / δ) • (x (j + 1) - x j)) ∧
      (∀ᵐ u : ℝ ∂volume, u ∈ Ioo (u₂ - (n : ℝ) * δ) u₂ →
        ∃ j < n, u ∈ Ioo (u₂ - ((j : ℝ) + 1) * δ) (u₂ - (j : ℝ) * δ) ∧
          ∀ i : Fin 3,
            deriv (fun r => polyBackCurve u₂ δ x n r i) u = (x j i - x (j + 1) i) / δ) := by
  intro n
  induction n with
  | zero =>
    intro _
    dsimp only [polyBackCurve]
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun u v => ?_, fun u hu => ?_, ?_⟩
    · rw [sub_self, norm_zero]; positivity
    · simp only [Nat.cast_zero, zero_mul, sub_zero] at hu
      exact Or.inl ⟨le_antisymm hu.2 hu.1, rfl⟩
    · refine Eventually.of_forall fun u hu => ?_
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hu
      exact False.elim (lt_irrefl u₂ (lt_trans hu.1 hu.2))
  | succ n ih =>
    intro hstep
    obtain ⟨ih_hi, ih_lo, ih_lip, ih_seg, ih_ae⟩ :=
      ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    let b_n : ℝ := u₂ - (n : ℝ) * δ
    have hb_next : u₂ - ((n + 1 : ℕ) : ℝ) * δ = b_n - δ := by
      dsimp only [b_n]; push_cast; ring
    obtain ⟨hr_hi, hr_lo, hr_mid, hr_lip⟩ := polyBackRamp_props (b := b_n) hδ
    have hnorm_n : ‖x (n + 1) - x n‖ ≤ 2 * δ := hstep n (Nat.lt_succ_self n)
    have h_hi : ∀ u : ℝ, u₂ ≤ u → polyBackCurve u₂ δ x (n + 1) u = x 0 := by
      intro u hu
      have hbn_le : b_n ≤ u := by
        dsimp only [b_n]
        have hnn : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
        linarith
      simp only [polyBackCurve]
      rw [ih_hi u hu, hr_hi u hbn_le, zero_smul, add_zero]
    have h_lo : ∀ u : ℝ, u ≤ u₂ - ((n + 1 : ℕ) : ℝ) * δ →
        polyBackCurve u₂ δ x (n + 1) u = x (n + 1) := by
      intro u hu
      rw [hb_next] at hu
      have hu_bn : u ≤ b_n := by linarith
      simp only [polyBackCurve]
      rw [ih_lo u hu_bn, hr_lo u hu, one_smul, add_sub_cancel]
    have h_eq_above : ∀ u : ℝ, b_n ≤ u →
        polyBackCurve u₂ δ x (n + 1) u = polyBackCurve u₂ δ x n u := by
      intro u hu
      simp only [polyBackCurve]
      rw [hr_hi u hu, zero_smul, add_zero]
    have h_eq_below : ∀ u : ℝ, u ≤ b_n →
        polyBackCurve u₂ δ x (n + 1) u =
          x n + polyBackRamp b_n δ u • (x (n + 1) - x n) := by
      intro u hu
      simp only [polyBackCurve]
      rw [ih_lo u hu]
    have h_lip_ord : ∀ u v : ℝ, u ≤ v →
        ‖polyBackCurve u₂ δ x (n + 1) u - polyBackCurve u₂ δ x (n + 1) v‖ ≤ 2 * (v - u) := by
      intro u v huv
      by_cases hv_le : v ≤ b_n
      · have hu_le : u ≤ b_n := le_trans huv hv_le
        rw [h_eq_below u hu_le, h_eq_below v hv_le]
        have hsub : (x n + polyBackRamp b_n δ u • (x (n + 1) - x n)) -
            (x n + polyBackRamp b_n δ v • (x (n + 1) - x n)) =
            (polyBackRamp b_n δ u - polyBackRamp b_n δ v) • (x (n + 1) - x n) := by
          ext i; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hsub, norm_smul, Real.norm_eq_abs]
        calc |polyBackRamp b_n δ u - polyBackRamp b_n δ v| * ‖x (n + 1) - x n‖
            ≤ (|u - v| / δ) * (2 * δ) :=
              mul_le_mul (hr_lip u v) hnorm_n (norm_nonneg _)
                (div_nonneg (abs_nonneg _) hδ.le)
          _ = 2 * |u - v| := by field_simp [hδ.ne']
          _ = 2 * (v - u) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      · push Not at hv_le
        by_cases hu_ge : b_n ≤ u
        · rw [h_eq_above u hu_ge, h_eq_above v hv_le.le]
          have h1 := ih_lip u v
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)] at h1
        · push Not at hu_ge
          have h1 : ‖polyBackCurve u₂ δ x (n + 1) u - polyBackCurve u₂ δ x (n + 1) b_n‖ ≤
              2 * (b_n - u) := by
            rw [h_eq_below u hu_ge.le, h_eq_below b_n le_rfl]
            have hsub : (x n + polyBackRamp b_n δ u • (x (n + 1) - x n)) -
                (x n + polyBackRamp b_n δ b_n • (x (n + 1) - x n)) =
                (polyBackRamp b_n δ u - polyBackRamp b_n δ b_n) • (x (n + 1) - x n) := by
              ext i; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [hsub, norm_smul, Real.norm_eq_abs]
            calc |polyBackRamp b_n δ u - polyBackRamp b_n δ b_n| * ‖x (n + 1) - x n‖
                ≤ (|u - b_n| / δ) * (2 * δ) :=
                  mul_le_mul (hr_lip u b_n) hnorm_n (norm_nonneg _)
                    (div_nonneg (abs_nonneg _) hδ.le)
              _ = 2 * |u - b_n| := by field_simp [hδ.ne']
              _ = 2 * (b_n - u) := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          have h2 : ‖polyBackCurve u₂ δ x (n + 1) b_n - polyBackCurve u₂ δ x (n + 1) v‖ ≤
              2 * (v - b_n) := by
            rw [h_eq_above b_n le_rfl, h_eq_above v hv_le.le]
            have hi' := ih_lip b_n v
            rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hi'
          have htri := norm_add_le
            (polyBackCurve u₂ δ x (n + 1) u - polyBackCurve u₂ δ x (n + 1) b_n)
            (polyBackCurve u₂ δ x (n + 1) b_n - polyBackCurve u₂ δ x (n + 1) v)
          have hadd :
              (polyBackCurve u₂ δ x (n + 1) u - polyBackCurve u₂ δ x (n + 1) b_n) +
              (polyBackCurve u₂ δ x (n + 1) b_n - polyBackCurve u₂ δ x (n + 1) v) =
              polyBackCurve u₂ δ x (n + 1) u - polyBackCurve u₂ δ x (n + 1) v := by abel
          rw [hadd] at htri
          linarith
    have h_lip : ∀ u v : ℝ,
        ‖polyBackCurve u₂ δ x (n + 1) u - polyBackCurve u₂ δ x (n + 1) v‖ ≤ 2 * |u - v| := by
      intro u v
      rcases le_total u v with huv | hvu
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
        exact h_lip_ord u v huv
      · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hvu)]
        exact h_lip_ord v u hvu
    have h_seg : ∀ u ∈ Icc (u₂ - ((n + 1 : ℕ) : ℝ) * δ) u₂,
        (u = u₂ ∧ polyBackCurve u₂ δ x (n + 1) u = x 0) ∨
        ∃ j < n + 1, u ∈ Icc (u₂ - ((j : ℝ) + 1) * δ) (u₂ - (j : ℝ) * δ) ∧
          polyBackCurve u₂ δ x (n + 1) u =
            x j + ((u₂ - (j : ℝ) * δ - u) / δ) • (x (j + 1) - x j) := by
      intro u hu
      rw [hb_next] at hu
      by_cases hu_le : u ≤ b_n
      · right
        refine ⟨n, Nat.lt_succ_self n, ?_, ?_⟩
        · have heq : u₂ - ((n : ℝ) + 1) * δ = b_n - δ := by dsimp only [b_n]; ring
          rw [heq]; exact ⟨hu.1, hu_le⟩
        · rw [h_eq_below u hu_le, hr_mid u ⟨hu.1, hu_le⟩]
      · push Not at hu_le
        rw [h_eq_above u hu_le.le]
        rcases ih_seg u ⟨hu_le.le, hu.2⟩ with h0 | ⟨j, hj, hmem, hform⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hmem, hform⟩
    have hne_bn : ∀ᵐ u : ℝ ∂volume, u ≠ b_n := by
      rw [ae_iff]
      have hs : {u : ℝ | ¬ u ≠ b_n} = ({b_n} : Set ℝ) := by ext u; simp
      rw [hs, measure_singleton]
    have h_ae : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo (u₂ - ((n + 1 : ℕ) : ℝ) * δ) u₂ →
        ∃ j < n + 1, u ∈ Ioo (u₂ - ((j : ℝ) + 1) * δ) (u₂ - (j : ℝ) * δ) ∧
          ∀ i : Fin 3,
            deriv (fun r => polyBackCurve u₂ δ x (n + 1) r i) u =
              (x j i - x (j + 1) i) / δ := by
      filter_upwards [ih_ae, hne_bn] with u hu_ih hu_ne hu_mem
      rw [hb_next] at hu_mem
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · refine ⟨n, Nat.lt_succ_self n, ?_, ?_⟩
        · have heq : u₂ - ((n : ℝ) + 1) * δ = b_n - δ := by dsimp only [b_n]; ring
          rw [heq]; exact ⟨hu_mem.1, hlt⟩
        · intro i
          have hev : (fun r => polyBackCurve u₂ δ x (n + 1) r i) =ᶠ[nhds u]
              (fun r => x n i + ((b_n - r) / δ) * (x (n + 1) i - x n i)) := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hu_mem.1, hlt⟩] with r hr
            rw [h_eq_below r hr.2.le, hr_mid r ⟨hr.1.le, hr.2.le⟩]
            simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [hev.deriv_eq]
          have hd : HasDerivAt
              (fun r : ℝ => x n i + ((b_n - r) / δ) * (x (n + 1) i - x n i))
              ((x n i - x (n + 1) i) / δ) u := by
            have hd1 : HasDerivAt (fun r : ℝ => ((b_n - r) / δ) * (x (n + 1) i - x n i))
                (((0 - 1) / δ) * (x (n + 1) i - x n i)) u :=
              (((hasDerivAt_const u b_n).sub (hasDerivAt_id u)).div_const δ).mul_const
                (x (n + 1) i - x n i)
            have hd2 := hd1.const_add (x n i)
            convert hd2 using 1
            field_simp [hδ.ne']; ring
          exact hd.deriv
      · obtain ⟨j, hj, hu_seg, hd_j⟩ := hu_ih ⟨hgt, hu_mem.2⟩
        refine ⟨j, Nat.lt_succ_of_lt hj, hu_seg, fun i => ?_⟩
        have hev : (fun r => polyBackCurve u₂ δ x (n + 1) r i) =ᶠ[nhds u]
            (fun r => polyBackCurve u₂ δ x n r i) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hu_mem.2⟩] with r hr
          rw [h_eq_above r hr.1.le]
        rw [hev.deriv_eq, hd_j i]
    exact ⟨h_hi, h_lo, h_lip, h_seg, h_ae⟩

/-- **Polygonal Backward Curve Approximate Causality (`polygonal_backward_curve_approx_causal`)**:
Given a `(k + 1)`-step backward frozen-cone chain from `(u₂, x 0)` down to
`(u₁, x (k + 1))` (`u₁ = u₂ - (k + 1) * δ`) with `0 < δ ≤ δ_W / 16` and
`100 * (M_dg + 1) * δ ≤ η ≤ 1 / 16`, the backward polygonal curve
`γ = polyBackCurve u₂ δ x (k + 1)` is `3`-Lipschitz on `[a_lo, u₂]`, maps `[u₁, u₂]` into
`K_inner`, hits `γ u₂ = x 0` and `γ u₁ = x (k + 1)`, and satisfies the a.e. spatial quadratic
speed bound `wᵀ H(u, γ u) w ≤ 1 + 5 * η` on `(u₁, u₂)`. -/
private lemma polygonal_backward_curve_approx_causal
    {W_ext K_inner : Set SpacetimePt4} {δ_W M_dg : ℝ}
    (hKi_sub_W : K_inner ⊆ W_ext) (hM_dg_nn : 0 ≤ M_dg)
    {g₁ : Sym2Field4}
    (hg₁_sync : ∀ z ∈ W_ext, g₁ z 0 0 = -1 ∧
      ∀ i : Fin 3, g₁ z 0 (spatialIdx4 i) = 0 ∧ g₁ z (spatialIdx4 i) 0 = 0)
    (hg₁_near : ∀ z ∈ W_ext, matL1Norm4 (g₁ z - etaMat4) ≤ 1 / 100)
    {a_lo u₂ δ η : ℝ} (hδ_pos : 0 < δ) (hδ_le_W : δ ≤ δ_W / 16)
    (hη_lo : 100 * (M_dg + 1) * δ ≤ η) (hη_hi : η ≤ 1 / 16)
    (k : ℕ) (x : ℕ → Vec3)
    (hball_sub : ∀ j ≤ k,
      Metric.closedBall (mkSpacetimePt4 (u₂ - (j : ℝ) * δ) (x j)) (δ_W / 4) ⊆ K_inner)
    (hlip_H : ∀ j ≤ k,
      let z_j := mkSpacetimePt4 (u₂ - (j : ℝ) * δ) (x j)
      ∀ w₁ ∈ Metric.closedBall z_j (δ_W / 4), ∀ w₂ ∈ Metric.closedBall z_j (δ_W / 4),
        ∀ i l : Fin 3,
          |admSpatialBlock4 g₁ w₁ i l - admSpatialBlock4 g₁ w₂ i l| ≤ M_dg * ‖w₁ - w₂‖)
    (hcone : ∀ j ≤ k,
      frozenConeQuad (admSpatialBlock4 g₁ (mkSpacetimePt4 (u₂ - (j : ℝ) * δ) (x j)))
        (x j) (x (j + 1)) ≤ (1 + η) ^ 2 * δ ^ 2) :
    let u₁ : ℝ := u₂ - ((k + 1 : ℕ) : ℝ) * δ
    let γ : ℝ → Vec3 := polyBackCurve u₂ δ x (k + 1)
    u₁ ≤ u₂ ∧
    γ u₂ = x 0 ∧
    γ u₁ = x (k + 1) ∧
    LipschitzOnWith 3 γ (Icc a_lo u₂) ∧
    (∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ K_inner) ∧
    (∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁ u₂ →
      let w : Fin 3 → ℝ := fun i => deriv (fun r => γ r i) u
      dotProduct w ((admSpatialBlock4 g₁ (mkSpacetimePt4 u (γ u))).mulVec w) ≤ 1 + 5 * η) := by
  intro u₁ γ
  have hη_nn : 0 ≤ η := le_trans (by positivity) hη_lo
  have hδW_nn : 0 ≤ δ_W := by linarith
  -- Step 1: `‖x (j + 1) - x j‖ ≤ 2 * δ` for all `j ≤ k`.
  have hstep_norm : ∀ j < k + 1, ‖x (j + 1) - x j‖ ≤ 2 * δ := by
    intro j hj_lt
    have hj : j ≤ k := Nat.lt_succ_iff.mp hj_lt
    let z_j := mkSpacetimePt4 (u₂ - (j : ℝ) * δ) (x j)
    have hzj_Ki : z_j ∈ K_inner :=
      hball_sub j hj (by rw [Metric.mem_closedBall, dist_self]; positivity)
    have hzj_W : z_j ∈ W_ext := hKi_sub_W hzj_Ki
    have hnear := sync_near_mink_spatial_bounds (hg₁_sync z_j hzj_W) (hg₁_near z_j hzj_W)
    have hq_lb := (hnear.2.1 (x (j + 1) - x j)).1
    change (99 / 100 : ℝ) * ‖x (j + 1) - x j‖ ^ 2 ≤
      frozenConeQuad (admSpatialBlock4 g₁ z_j) (x j) (x (j + 1)) at hq_lb
    have hq_ub := hcone j hj
    have h17 : (1 + η) ^ 2 ≤ (17 / 16 : ℝ) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hsq_le : ‖x (j + 1) - x j‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right h17 (sq_nonneg δ)
      nlinarith [hq_lb, hq_ub, hm, sq_nonneg δ]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  obtain ⟨hp_hi, hp_lo, hp_lip, hp_seg, hp_ae⟩ :=
    polyBackCurve_props (u₂ := u₂) hδ_pos x (k + 1) hstep_norm
  have hu1_le_u2 : u₁ ≤ u₂ := by
    dsimp only [u₁]
    have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
    linarith
  have hlip2 : LipschitzWith 2 γ := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat]
    exact hp_lip u v
  have hlip3 : LipschitzOnWith 3 γ (Icc a_lo u₂) :=
    (hlip2.weaken (by norm_num : (2 : NNReal) ≤ 3)).lipschitzOnWith
  -- Step 2: Every segment point `(u, γ u)` on `[u₂ - (j + 1) * δ, u₂ - j * δ]` lies in
  -- `Metric.closedBall z_j (δ_W / 4) ⊆ K_inner`.
  have hseg_ball : ∀ j ≤ k, ∀ u ∈ Icc (u₂ - ((j : ℝ) + 1) * δ) (u₂ - (j : ℝ) * δ),
      γ u = x j + ((u₂ - (j : ℝ) * δ - u) / δ) • (x (j + 1) - x j) →
      mkSpacetimePt4 u (γ u) ∈
        Metric.closedBall (mkSpacetimePt4 (u₂ - (j : ℝ) * δ) (x j)) (δ_W / 4) := by
    intro j hj u hu hγu
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdt : |u - (u₂ - (j : ℝ) * δ)| ≤ δ :=
      abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hdx : ‖γ u - x j‖ ≤ 2 * δ := by
      rw [hγu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h01 : |(u₂ - (j : ℝ) * δ - u) / δ| ≤ 1 := by
        rw [abs_div, abs_of_pos hδ_pos, abs_sub_comm]
        exact (div_le_one hδ_pos).mpr hdt
      calc |(u₂ - (j : ℝ) * δ - u) / δ| * ‖x (j + 1) - x j‖
          ≤ 1 * (2 * δ) :=
            mul_le_mul h01 (hstep_norm j (Nat.lt_succ_of_le hj)) (norm_nonneg _) zero_le_one
        _ = 2 * δ := one_mul _
    have htot := sec3_mkSpacetimePt4_sub_norm_le_add u (u₂ - (j : ℝ) * δ) (γ u) (x j)
    linarith
  have hmaps : ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ K_inner := by
    intro u hu
    rcases hp_seg u hu with ⟨hu_eq, hγ_eq⟩ | ⟨j, hj_lt, hu_j, hγ_j⟩
    · dsimp only [γ]
      rw [hγ_eq, hu_eq]
      have h0 : mkSpacetimePt4 u₂ (x 0) = mkSpacetimePt4 (u₂ - ((0 : ℕ) : ℝ) * δ) (x 0) := by
        simp
      rw [h0]
      exact hball_sub 0 (Nat.zero_le k) (by rw [Metric.mem_closedBall, dist_self]; positivity)
    · have hj : j ≤ k := Nat.lt_succ_iff.mp hj_lt
      exact hball_sub j hj (hseg_ball j hj u hu_j hγ_j)
  -- Step 3: Quadratic spatial speed bound `wᵀ H(u, γ u) w ≤ 1 + 5 * η` a.e. on `Ioo u₁ u₂`.
  have hspeed : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁ u₂ →
      let w : Fin 3 → ℝ := fun i => deriv (fun r => γ r i) u
      dotProduct w ((admSpatialBlock4 g₁ (mkSpacetimePt4 u (γ u))).mulVec w) ≤ 1 + 5 * η := by
    filter_upwards [hp_ae] with u hu_ae hu_ioo
    obtain ⟨j, hj_lt, hu_j, hderiv_j⟩ := hu_ae hu_ioo
    have hj : j ≤ k := Nat.lt_succ_iff.mp hj_lt
    intro w
    have hw_eq : ∀ i : Fin 3, w i = (x j i - x (j + 1) i) / δ := hderiv_j
    let z_j := mkSpacetimePt4 (u₂ - (j : ℝ) * δ) (x j)
    let z_u := mkSpacetimePt4 u (γ u)
    have hγu_eq : γ u = x j + ((u₂ - (j : ℝ) * δ - u) / δ) • (x (j + 1) - x j) := by
      rcases hp_seg u ⟨hu_ioo.1.le, hu_ioo.2.le⟩ with ⟨hu_eq, _⟩ | ⟨j', _hj'_lt, hu_j', hγ_j'⟩
      · exfalso; exact ne_of_lt hu_ioo.2 hu_eq
      · have hjj' : j' = j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith [hu_j.2, hu_j'.1, mul_le_mul_of_nonneg_right h1 hδ_pos.le]
          · have h1 : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith [hu_j.1, hu_j'.2, mul_le_mul_of_nonneg_right h1 hδ_pos.le]
        subst hjj'
        exact hγ_j'
    have hzu_ball : z_u ∈ Metric.closedBall z_j (δ_W / 4) :=
      hseg_ball j hj u ⟨hu_j.1.le, hu_j.2.le⟩ hγu_eq
    have hzj_ball : z_j ∈ Metric.closedBall z_j (δ_W / 4) := by
      rw [Metric.mem_closedBall, dist_self]; positivity
    -- Bound `‖z_u - z_j‖ ≤ 3 * δ` and `|w i| ≤ 2`.
    have hdist_zu_zj : ‖z_u - z_j‖ ≤ 3 * δ := by
      have hdt : |u - (u₂ - (j : ℝ) * δ)| ≤ δ :=
        abs_le.mpr ⟨by linarith [hu_j.1], by linarith [hu_j.2]⟩
      have hdx : ‖γ u - x j‖ ≤ 2 * δ := by
        rw [hγu_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h01 : |(u₂ - (j : ℝ) * δ - u) / δ| ≤ 1 := by
          rw [abs_div, abs_of_pos hδ_pos, abs_sub_comm]
          exact (div_le_one hδ_pos).mpr hdt
        calc |(u₂ - (j : ℝ) * δ - u) / δ| * ‖x (j + 1) - x j‖
            ≤ 1 * (2 * δ) :=
              mul_le_mul h01 (hstep_norm j hj_lt) (norm_nonneg _) zero_le_one
          _ = 2 * δ := one_mul _
      have htot := sec3_mkSpacetimePt4_sub_norm_le_add u (u₂ - (j : ℝ) * δ) (γ u) (x j)
      linarith
    have hw_abs : ∀ i : Fin 3, |w i| ≤ 2 := by
      intro i
      rw [hw_eq i, abs_div, abs_of_pos hδ_pos, abs_sub_comm]
      refine (div_le_iff₀ hδ_pos).mpr ?_
      have hcoord : |x (j + 1) i - x j i| ≤ ‖x (j + 1) - x j‖ := by
        have h1 := PiLp.norm_apply_le (x (j + 1) - x j) i
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using h1
      exact le_trans hcoord (hstep_norm j hj_lt)
    -- Frozen-point quadratic bound `wᵀ H(z_j) w ≤ (1 + η)²`.
    have hquad_zj : dotProduct w ((admSpatialBlock4 g₁ z_j).mulVec w) ≤ (1 + η) ^ 2 := by
      have hsub_v : ∀ i : Fin 3, x (j + 1) i - x j i = - (δ * w i) := fun i => by
        rw [hw_eq i]; field_simp [hδ_pos.ne']; ring
      have hrel : frozenConeQuad (admSpatialBlock4 g₁ z_j) (x j) (x (j + 1)) =
          δ ^ 2 * dotProduct w ((admSpatialBlock4 g₁ z_j).mulVec w) := by
        unfold frozenConeQuad
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, PiLp.sub_apply,
          hsub_v 0, hsub_v 1, hsub_v 2]
        ring
      have hc := hcone j hj
      rw [hrel] at hc
      have hpos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      nlinarith
    -- Drift `|wᵀ H(z_u) w - wᵀ H(z_j) w| ≤ 108 * M_dg * δ ≤ 2 * η`.
    have hdrift : |dotProduct w ((admSpatialBlock4 g₁ z_u).mulVec w) -
        dotProduct w ((admSpatialBlock4 g₁ z_j).mulVec w)| ≤ 108 * M_dg * δ := by
      have hdiff_eq : dotProduct w ((admSpatialBlock4 g₁ z_u).mulVec w) -
          dotProduct w ((admSpatialBlock4 g₁ z_j).mulVec w) =
          ∑ i : Fin 3, ∑ l : Fin 3,
            w i * (admSpatialBlock4 g₁ z_u i l - admSpatialBlock4 g₁ z_j i l) * w l := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      rw [hdiff_eq]
      have hterm : ∀ i l : Fin 3,
          |w i * (admSpatialBlock4 g₁ z_u i l - admSpatialBlock4 g₁ z_j i l) * w l| ≤
            12 * M_dg * δ := by
        intro i l
        rw [abs_mul, abs_mul]
        have hH := hlip_H j hj z_u hzu_ball z_j hzj_ball i l
        have hH' : |admSpatialBlock4 g₁ z_u i l - admSpatialBlock4 g₁ z_j i l| ≤
            3 * M_dg * δ := by
          calc |admSpatialBlock4 g₁ z_u i l - admSpatialBlock4 g₁ z_j i l|
              ≤ M_dg * ‖z_u - z_j‖ := hH
            _ ≤ M_dg * (3 * δ) := mul_le_mul_of_nonneg_left hdist_zu_zj hM_dg_nn
            _ = 3 * M_dg * δ := by ring
        have h1 : |w i| * |admSpatialBlock4 g₁ z_u i l - admSpatialBlock4 g₁ z_j i l| ≤
            2 * (3 * M_dg * δ) :=
          mul_le_mul (hw_abs i) hH' (abs_nonneg _) (by positivity)
        calc |w i| * |admSpatialBlock4 g₁ z_u i l - admSpatialBlock4 g₁ z_j i l| * |w l|
            ≤ (2 * (3 * M_dg * δ)) * 2 :=
              mul_le_mul h1 (hw_abs l) (abs_nonneg _) (by positivity)
          _ = 12 * M_dg * δ := by ring
      calc |∑ i : Fin 3, ∑ l : Fin 3,
              w i * (admSpatialBlock4 g₁ z_u i l - admSpatialBlock4 g₁ z_j i l) * w l|
          ≤ ∑ i : Fin 3, ∑ l : Fin 3,
              |w i * (admSpatialBlock4 g₁ z_u i l - admSpatialBlock4 g₁ z_j i l) * w l| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, ∑ _l : Fin 3, (12 * M_dg * δ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hterm i l
        _ = 108 * M_dg * δ := by simp; ring
    have h108_le : 108 * M_dg * δ ≤ 2 * η := by nlinarith [hη_lo, hδ_pos, hM_dg_nn]
    have hdr_ub : dotProduct w ((admSpatialBlock4 g₁ z_u).mulVec w) -
        dotProduct w ((admSpatialBlock4 g₁ z_j).mulVec w) ≤ 2 * η :=
      le_trans (le_abs_self _) (le_trans hdrift h108_le)
    nlinarith [hquad_zj, hdr_ub, hη_nn, hη_hi]
  exact ⟨hu1_le_u2, hp_hi u₂ le_rfl, hp_lo u₁ le_rfl, hlip3, hmaps, hspeed⟩

/-- **Zero of Future-Causal Current with Linear Divergence on `truncSyncPast4`
(`zero_of_future_causal_linear_div_on_truncPast`)**:
Combines `single_step_backward_frozen_cone_pos`, `polygonal_backward_curve_approx_causal`, and
`arzela_ascoli_approxSyncTimeCausal4` to prove that any `C^∞` future-causal current `J` on `U_box`
with `|div J| ≤ C_div * J⁰` on `K_inner` and `J⁰ = 0` for `z 0 ≤ S.u_slice` vanishes identically
(`J z 0 = 0`) on `S.truncSyncPast4 z_target`. -/
private lemma zero_of_future_causal_linear_div_on_truncPast
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {z_target : SpacetimePt4} (_hz_target : z_target ∈ S.P)
    {W_ext U_mid K_mid K_inner U_box : Set SpacetimePt4} {δ_W M_dg C_div : ℝ}
    (hW_sub_P : W_ext ⊆ S.P)
    (hU_mid_open : IsOpen U_mid) (hKi_comp : IsCompact K_inner)
    (hK0_sub_Umid : S.truncSyncPast4 z_target ⊆ U_mid)
    (hUmid_sub_Kmid : U_mid ⊆ K_mid)
    (hKmid_sub_Ki : K_mid ⊆ K_inner)
    (hKi_sub_U : K_inner ⊆ U_box)
    (hU_sub_W : U_box ⊆ W_ext)
    (hδW_pos : 0 < δ_W) (hM_dg_nn : 0 ≤ M_dg) (hC_div_pos : 0 < C_div)
    (hKmid_lip : ∀ z_b ∈ K_mid,
      Metric.closedBall z_b (δ_W / 4) ⊆ K_inner ∧
      ∀ w₁ ∈ Metric.closedBall z_b (δ_W / 4), ∀ w₂ ∈ Metric.closedBall z_b (δ_W / 4),
        ∀ i j : Fin 3,
          |admSpatialBlock4 T.g_sync w₁ i j - admSpatialBlock4 T.g_sync w₂ i j| ≤
            M_dg * ‖w₁ - w₂‖)
    {J : SpacetimePt4 → Fin 4 → ℝ}
    (hJ_causal : ∀ z ∈ U_box, IsFutureCausalRel4 T.g_sync z syncUnitE0 (J z))
    (hJ_low : ∀ z ∈ U_box, z 0 ≤ S.u_slice → J z 0 = 0)
    (hsingle_step : ∀ {z_b : SpacetimePt4},
      Metric.closedBall z_b (δ_W / 4) ⊆ K_inner →
      (∀ w₁ ∈ Metric.closedBall z_b (δ_W / 4), ∀ w₂ ∈ Metric.closedBall z_b (δ_W / 4),
        ∀ i j : Fin 3,
          |admSpatialBlock4 T.g_sync w₁ i j - admSpatialBlock4 T.g_sync w₂ i j| ≤
            M_dg * ‖w₁ - w₂‖) →
      0 < J z_b 0 →
      ∀ {δ η : ℝ}, 0 < δ → δ ≤ δ_W / 16 → δ ≤ 1 / (2 * C_div) →
        100 * (M_dg + 1) * δ ≤ η → η ≤ 1 / 4 →
        ∃ x_a : Vec3,
          frozenConeQuad (admSpatialBlock4 T.g_sync z_b) (spatialPart4 z_b) x_a ≤
            (1 + η) ^ 2 * δ ^ 2 ∧
          0 < J (mkSpacetimePt4 (z_b 0 - δ) x_a) 0) :
    ∀ z ∈ S.truncSyncPast4 z_target, J z 0 = 0 := by
  classical
  have hP_sub_sync : S.P ⊆ T.U_sync := S.hP_sub_sync
  have hW_sub_sync : W_ext ⊆ T.U_sync := Subset.trans hW_sub_P hP_sub_sync
  have hJ0_nn : ∀ z ∈ U_box, 0 ≤ J z 0 := by
    intro z hz
    have h2 := (hJ_causal z hz).2
    have hpair : dotProduct (J z) ((T.g_sync z).mulVec syncUnitE0) = - J z 0 := by
      have hs := T.hg_sync_sync z (hW_sub_sync (hU_sub_W hz))
      have h10 := (hs.2 0).2; change T.g_sync z 1 0 = 0 at h10
      have h20 := (hs.2 1).2; change T.g_sync z 2 0 = 0 at h20
      have h30 := (hs.2 2).2; change T.g_sync z 3 0 = 0 at h30
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, syncUnitE0, hs.1, h10, h20, h30]
    linarith
  intro z_bad hz_bad_K0
  by_contra hne_zero
  have hz_bad_Umid : z_bad ∈ U_mid := hK0_sub_Umid hz_bad_K0
  have hz_bad_Kmid : z_bad ∈ K_mid := hUmid_sub_Kmid hz_bad_Umid
  have hz_bad_U : z_bad ∈ U_box := hKi_sub_U (hKmid_sub_Ki hz_bad_Kmid)
  have hJz_pos : 0 < J z_bad 0 :=
    lt_of_le_of_ne (hJ0_nn z_bad hz_bad_U) (Ne.symm hne_zero)
  have hz_def := hz_bad_K0
  rw [S.htruncPast_def z_target] at hz_def
  obtain ⟨_hz_bad_P, huz_ge, huz_le, γ_hi, hγ_hi_causal, hγ_hi_lo, hγ_hi_hi⟩ := hz_def
  have huz_gt : S.u_slice < z_bad 0 := by
    rcases lt_or_eq_of_le huz_ge with hlt | heq
    · exact hlt
    · exfalso
      have hz0 := hJ_low z_bad hz_bad_U heq.symm.le
      linarith
  let Δu : ℝ := z_bad 0 - S.u_slice
  have hΔu_pos : 0 < Δu := sub_pos.mpr huz_gt
  -- Choose `N_0` so that for every `m : ℕ`, `N_m = m + (N_0 + 1)` gives small `δ_m` and `η_m`.
  let B_req : ℝ :=
    max (Δu / (δ_W / 16))
      (max (Δu / (1 / (2 * C_div))) (1600 * (M_dg + 1) * Δu))
  obtain ⟨N_0, hN_0_gt⟩ := exists_nat_gt B_req
  let N_fn : ℕ → ℕ := fun m => m + (N_0 + 1)
  let δ_fn : ℕ → ℝ := fun m => Δu / (N_fn m : ℝ)
  let η_fn : ℕ → ℝ := fun m => 100 * (M_dg + 1) * δ_fn m
  have hN_pos : ∀ m : ℕ, 0 < (N_fn m : ℝ) := by
    intro m; dsimp only [N_fn]; positivity
  have hN_ge_B : ∀ m : ℕ, B_req < (N_fn m : ℝ) := by
    intro m
    have hle : (N_0 : ℝ) < (N_fn m : ℝ) := by
      dsimp only [N_fn]; push_cast; linarith
    exact lt_trans hN_0_gt hle
  have hδ_pos : ∀ m : ℕ, 0 < δ_fn m := fun m => div_pos hΔu_pos (hN_pos m)
  have hδ_le_W : ∀ m : ℕ, δ_fn m ≤ δ_W / 16 := by
    intro m
    have hB : Δu / (δ_W / 16) ≤ (N_fn m : ℝ) :=
      le_trans (le_max_left _ _) (hN_ge_B m).le
    rw [div_le_iff₀ (by positivity : 0 < δ_W / 16)] at hB
    exact (div_le_iff₀ (hN_pos m)).mpr (by linarith)
  have hδ_le_C : ∀ m : ℕ, δ_fn m ≤ 1 / (2 * C_div) := by
    intro m
    have hB : Δu / (1 / (2 * C_div)) ≤ (N_fn m : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hN_ge_B m).le
    rw [div_le_iff₀ (by positivity : 0 < 1 / (2 * C_div))] at hB
    exact (div_le_iff₀ (hN_pos m)).mpr (by linarith)
  have hη_hi16 : ∀ m : ℕ, η_fn m ≤ 1 / 16 := by
    intro m
    have hB : 1600 * (M_dg + 1) * Δu ≤ (N_fn m : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hN_ge_B m).le
    dsimp only [η_fn, δ_fn]
    have h1 : 100 * (M_dg + 1) * (Δu / (N_fn m : ℝ)) =
        (100 * (M_dg + 1) * Δu) / (N_fn m : ℝ) := by ring
    rw [h1, div_le_iff₀ (hN_pos m)]
    linarith
  -- Construct for each `m : ℕ` a recursive backward spatial sequence `x_seq m : ℕ → Vec3`.
  let t_fn : ℕ → ℕ → ℝ := fun m j => z_bad 0 - (j : ℝ) * δ_fn m
  let stepPred (m j : ℕ) (x_curr x_a : Vec3) : Prop :=
    frozenConeQuad
      (admSpatialBlock4 T.g_sync (mkSpacetimePt4 (t_fn m j) x_curr)) x_curr x_a ≤
      (1 + η_fn m) ^ 2 * (δ_fn m) ^ 2 ∧
    0 < J (mkSpacetimePt4 (t_fn m j - δ_fn m) x_a) 0
  let x_seq (m : ℕ) : ℕ → Vec3 := fun j =>
    Nat.rec (spatialPart4 z_bad)
      (fun j' x_curr =>
        if h : ∃ x_a : Vec3, stepPred m j' x_curr x_a then Classical.choose h else x_curr)
      j
  let z_seq (m j : ℕ) : SpacetimePt4 := mkSpacetimePt4 (t_fn m j) (x_seq m j)
  have ht_succ : ∀ m j : ℕ, t_fn m (j + 1) = t_fn m j - δ_fn m := by
    intro m j; dsimp only [t_fn]; push_cast; ring
  have hz_seq_zero : ∀ m : ℕ, z_seq m 0 = z_bad := by
    intro m
    dsimp only [z_seq, t_fn, x_seq]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact mkSpacetimePt4_eta z_bad
  have hstep_advance : ∀ m j : ℕ,
      z_seq m j ∈ K_mid → 0 < J (z_seq m j) 0 →
      frozenConeQuad (admSpatialBlock4 T.g_sync (z_seq m j))
        (x_seq m j) (x_seq m (j + 1)) ≤ (1 + η_fn m) ^ 2 * (δ_fn m) ^ 2 ∧
      0 < J (z_seq m (j + 1)) 0 := by
    intro m j hz_Kmid hJ_pos
    obtain ⟨hball_j, hlip_j⟩ := hKmid_lip (z_seq m j) hz_Kmid
    have hsp_eq : spatialPart4 (z_seq m j) = x_seq m j := by
      ext i; fin_cases i <;> rfl
    have ht_eq : (z_seq m j) 0 = t_fn m j := rfl
    have hex : ∃ x_a : Vec3, stepPred m j (x_seq m j) x_a := by
      obtain ⟨x_a, hq, hJp⟩ := hsingle_step hball_j hlip_j hJ_pos
        (hδ_pos m) (hδ_le_W m) (hδ_le_C m) le_rfl (le_trans (hη_hi16 m) (by norm_num))
      rw [hsp_eq] at hq
      rw [ht_eq] at hJp
      have hzeq : mkSpacetimePt4 (t_fn m j) (x_seq m j) = z_seq m j := rfl
      refine ⟨x_a, ?_, hJp⟩
      rw [hzeq]; exact hq
    have hx_succ : x_seq m (j + 1) = Classical.choose hex := by
      change (if h : ∃ x_a : Vec3, stepPred m j (x_seq m j) x_a then
        Classical.choose h else x_seq m j) = Classical.choose hex
      split_ifs
      rfl
    obtain ⟨hq_ch, hJ_ch⟩ := Classical.choose_spec hex
    refine ⟨?_, ?_⟩
    · dsimp only [z_seq]; rwa [hx_succ]
    · dsimp only [z_seq]; rwa [ht_succ m j, hx_succ]
  -- For every `m`, the chain must exit `K_mid` at some `n ≤ N_fn m`.
  have hex_exit : ∀ m : ℕ, ∃ n : ℕ, n ≤ N_fn m ∧ z_seq m n ∉ K_mid := by
    intro m
    by_contra h_all
    push Not at h_all
    have hJ_all : ∀ j ≤ N_fn m, 0 < J (z_seq m j) 0 := by
      intro j
      induction j with
      | zero =>
        intro _; rw [hz_seq_zero m]; exact hJz_pos
      | succ j ih =>
        intro hj_le
        have hj' : j ≤ N_fn m := Nat.le_of_succ_le hj_le
        exact (hstep_advance m j (h_all j hj') (ih hj')).2
    have hN_pos_J := hJ_all (N_fn m) le_rfl
    have hzN_U : z_seq m (N_fn m) ∈ U_box :=
      hKi_sub_U (hKmid_sub_Ki (h_all (N_fn m) le_rfl))
    have htN : (z_seq m (N_fn m)) 0 = S.u_slice := by
      change z_bad 0 - (N_fn m : ℝ) * (Δu / (N_fn m : ℝ)) = S.u_slice
      have hne : (N_fn m : ℝ) ≠ 0 := (hN_pos m).ne'
      dsimp only [Δu]
      field_simp [hne]; ring
    have hJ0 := hJ_low (z_seq m (N_fn m)) hzN_U htN.le
    linarith
  let n_exit : ℕ → ℕ := fun m => Nat.find (hex_exit m)
  have hn_exit_pos : ∀ m : ℕ, 1 ≤ n_exit m := by
    intro m
    by_contra hlt1
    have h0 : n_exit m = 0 := by omega
    have hspec := (Nat.find_spec (hex_exit m)).2
    dsimp only [n_exit] at h0
    rw [h0, hz_seq_zero m] at hspec
    exact hspec hz_bad_Kmid
  let k_fn : ℕ → ℕ := fun m => n_exit m - 1
  have hk_succ : ∀ m : ℕ, k_fn m + 1 = n_exit m := fun m =>
    Nat.sub_add_cancel (hn_exit_pos m)
  have hk_le_N : ∀ m : ℕ, k_fn m + 1 ≤ N_fn m := fun m => by
    rw [hk_succ m]; exact (Nat.find_spec (hex_exit m)).1
  have hz_in_Kmid : ∀ m : ℕ, ∀ j ≤ k_fn m, z_seq m j ∈ K_mid := by
    intro m j hj
    have hk := hk_succ m
    have hlt : j < Nat.find (hex_exit m) := by
      change j < n_exit m; omega
    have hj_le_N : j ≤ N_fn m := le_trans (Nat.le_succ_of_le hj) (hk_le_N m)
    by_contra hnot
    exact Nat.find_min (hex_exit m) hlt ⟨hj_le_N, hnot⟩
  have hz_exit_not_Umid : ∀ m : ℕ, z_seq m (k_fn m + 1) ∈ U_midᶜ := by
    intro m hmem
    have hnot : z_seq m (n_exit m) ∉ K_mid := (Nat.find_spec (hex_exit m)).2
    rw [← hk_succ m] at hnot
    exact hnot (hUmid_sub_Kmid hmem)
  have hcone_before_exit : ∀ m : ℕ, ∀ j ≤ k_fn m,
      frozenConeQuad (admSpatialBlock4 T.g_sync (z_seq m j))
        (x_seq m j) (x_seq m (j + 1)) ≤ (1 + η_fn m) ^ 2 * (δ_fn m) ^ 2 := by
    intro m
    have hJ_pos_k : ∀ j ≤ k_fn m, 0 < J (z_seq m j) 0 := by
      intro j
      induction j with
      | zero =>
        intro _; rw [hz_seq_zero m]; exact hJz_pos
      | succ j ih =>
        intro hj_le
        have hj' : j ≤ k_fn m := Nat.le_of_succ_le hj_le
        exact (hstep_advance m j (hz_in_Kmid m j hj') (ih hj')).2
    intro j hj
    exact (hstep_advance m j (hz_in_Kmid m j hj) (hJ_pos_k j hj)).1
  -- Build the polygonal sequence `(u₁_seq m, u₂_seq m, γ_seq m)` for Arzelà–Ascoli on `K_inner`.
  let u₁_seq : ℕ → ℝ := fun m => z_bad 0 - ((k_fn m + 1 : ℕ) : ℝ) * δ_fn m
  let u₂_seq : ℕ → ℝ := fun _ => z_bad 0
  let η_seq : ℕ → ℝ := fun m => 5 * η_fn m
  let γ_seq : ℕ → ℝ → Vec3 := fun m =>
    polyBackCurve (z_bad 0) (δ_fn m) (x_seq m) (k_fn m + 1)
  have hpoly : ∀ m : ℕ,
      u₁_seq m ≤ z_bad 0 ∧
      γ_seq m (z_bad 0) = spatialPart4 z_bad ∧
      γ_seq m (u₁_seq m) = x_seq m (k_fn m + 1) ∧
      LipschitzOnWith 3 (γ_seq m) (Icc S.u_slice (z_bad 0)) ∧
      (∀ u ∈ Icc (u₁_seq m) (z_bad 0), mkSpacetimePt4 u (γ_seq m u) ∈ K_inner) ∧
      (∀ᵐ u : ℝ ∂volume, u ∈ Ioo (u₁_seq m) (z_bad 0) →
        let w : Fin 3 → ℝ := fun i => deriv (fun r => γ_seq m r i) u
        dotProduct w ((admSpatialBlock4 T.g_sync (mkSpacetimePt4 u (γ_seq m u))).mulVec w) ≤
          1 + η_seq m) := by
    intro m
    have hp := polygonal_backward_curve_approx_causal
      (Subset.trans hKi_sub_U hU_sub_W) hM_dg_nn
      (fun z hz => T.hg_sync_sync z (hW_sub_sync hz))
      (fun z hz => T.hg_sync_near_mink z (hW_sub_sync hz))
      (a_lo := S.u_slice) (u₂ := z_bad 0) (hδ_pos m) (hδ_le_W m)
      le_rfl (hη_hi16 m) (k_fn m) (x_seq m)
      (fun j hj => (hKmid_lip (z_seq m j) (hz_in_Kmid m j hj)).1)
      (fun j hj => (hKmid_lip (z_seq m j) (hz_in_Kmid m j hj)).2)
      (fun j hj => hcone_before_exit m j hj)
    have hx0 : x_seq m 0 = spatialPart4 z_bad := rfl
    rwa [hx0] at hp
  have hu_range : ∀ m : ℕ, S.u_slice ≤ u₁_seq m ∧ u₁_seq m ≤ u₂_seq m ∧ u₂_seq m ≤ z_bad 0 := by
    intro m
    refine ⟨?_, (hpoly m).1, le_rfl⟩
    dsimp only [u₁_seq, δ_fn, Δu]
    have hle : ((k_fn m + 1 : ℕ) : ℝ) ≤ (N_fn m : ℝ) := by exact_mod_cast hk_le_N m
    have hmul : ((k_fn m + 1 : ℕ) : ℝ) * ((z_bad 0 - S.u_slice) / (N_fn m : ℝ)) ≤
        (N_fn m : ℝ) * ((z_bad 0 - S.u_slice) / (N_fn m : ℝ)) :=
      mul_le_mul_of_nonneg_right hle (div_nonneg hΔu_pos.le (hN_pos m).le)
    have heq : (N_fn m : ℝ) * ((z_bad 0 - S.u_slice) / (N_fn m : ℝ)) = z_bad 0 - S.u_slice :=
      mul_div_cancel₀ _ (hN_pos m).ne'
    linarith
  have hη_nn : ∀ m : ℕ, 0 ≤ η_seq m := fun m => by
    dsimp only [η_seq, η_fn]; positivity
  have hη_tend : Tendsto η_seq atTop (nhds 0) := by
    have hinv : Tendsto (fun m : ℕ => ((N_fn m : ℝ))⁻¹) atTop (nhds 0) :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N_0 + 1))).inv_tendsto_atTop
    have hcm := hinv.const_mul (500 * (M_dg + 1) * Δu)
    rw [mul_zero] at hcm
    refine hcm.congr fun m => ?_
    dsimp only [η_seq, η_fn, δ_fn]
    ring
  have hg_cont : ∀ i j : Fin 3,
      ContinuousOn (fun z => admSpatialBlock4 T.g_sync z i j) K_inner :=
    fun i j =>
      (T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn.mono
        (Subset.trans hKi_sub_U (Subset.trans hU_sub_W hW_sub_sync))
  obtain ⟨φ, u₁_star, u₂_star, γ_star, hφ_mono, hu1_ge, hu12_st, _hu2_le,
      hu1_t, hu2_t, hγst_lip, hunif_st, hγst_causal⟩ :=
    arzela_ascoli_approxSyncTimeCausal4 hKi_comp
      (fun z hz => T.hg_sync_sync z (hW_sub_sync (hU_sub_W (hKi_sub_U hz))))
      (fun z hz => T.hg_sync_vac.lorentzian.symm z (hW_sub_sync (hU_sub_W (hKi_sub_U hz))))
      (fun z hz => T.hg_sync_near_mink z (hW_sub_sync (hU_sub_W (hKi_sub_U hz))))
      hg_cont huz_ge hu_range hη_nn hη_tend
      (fun m => (hpoly m).2.2.2.1)
      (fun m => (hpoly m).2.2.2.2.1)
      (fun m => (hpoly m).2.2.2.2.2)
  have hu2_eq : u₂_star = z_bad 0 :=
    tendsto_nhds_unique hu2_t tendsto_const_nhds
  -- Endpoint convergence of `γ_seq (φ r) (u_fn r) → γ_star u_lim`.
  have hγ_end_tend : ∀ (u_fn : ℕ → ℝ) (u_lim : ℝ),
      (∀ r : ℕ, u_fn r ∈ Icc S.u_slice (z_bad 0)) →
      u_lim ∈ Icc S.u_slice (z_bad 0) →
      Tendsto u_fn atTop (nhds u_lim) →
      Tendsto (fun r : ℕ => γ_seq (φ r) (u_fn r)) atTop (nhds (γ_star u_lim)) := by
    intro u_fn u_lim huf_mem hul_mem huf_t
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [huf_t.eventually (Metric.ball_mem_nhds u_lim (by positivity : 0 < ε / 6)),
      hunif_st (ε / 2) (half_pos hε)] with r hr1 hr2
    rw [Real.dist_eq] at hr1
    rw [dist_eq_norm]
    have hlip_d : ‖γ_seq (φ r) (u_fn r) - γ_seq (φ r) u_lim‖ ≤ 3 * |u_fn r - u_lim| := by
      have h1 := ((hpoly (φ r)).2.2.2.1).dist_le_mul (u_fn r) (huf_mem r) u_lim hul_mem
      rwa [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat] at h1
    have htr := norm_add_le (γ_seq (φ r) (u_fn r) - γ_seq (φ r) u_lim)
      (γ_seq (φ r) u_lim - γ_star u_lim)
    have heq : (γ_seq (φ r) (u_fn r) - γ_seq (φ r) u_lim) +
        (γ_seq (φ r) u_lim - γ_star u_lim) = γ_seq (φ r) (u_fn r) - γ_star u_lim := by abel
    rw [heq] at htr
    linarith [hr2 u_lim hul_mem]
  have hγ_u2_eq : γ_star (z_bad 0) = spatialPart4 z_bad := by
    have ht1 := hγ_end_tend (fun _ => z_bad 0) (z_bad 0)
      (fun _ => ⟨huz_ge, le_rfl⟩) ⟨huz_ge, le_rfl⟩ tendsto_const_nhds
    have hconst : (fun r : ℕ => γ_seq (φ r) (z_bad 0)) = fun _ => spatialPart4 z_bad := by
      ext r i; rw [(hpoly (φ r)).2.1]
    rw [hconst] at ht1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  let z_star : SpacetimePt4 := mkSpacetimePt4 u₁_star (γ_star u₁_star)
  have hz_exit_tend :
      Tendsto (fun r : ℕ => z_seq (φ r) (k_fn (φ r) + 1)) atTop (nhds z_star) := by
    have hu1_mem : ∀ r : ℕ, u₁_seq (φ r) ∈ Icc S.u_slice (z_bad 0) :=
      fun r => ⟨(hu_range (φ r)).1, (hu_range (φ r)).2.1⟩
    have hul_mem : u₁_star ∈ Icc S.u_slice (z_bad 0) :=
      ⟨hu1_ge, hu2_eq ▸ hu12_st⟩
    have hsp_t := hγ_end_tend (u₁_seq ∘ φ) u₁_star hu1_mem hul_mem hu1_t
    have heq_z : (fun r : ℕ => z_seq (φ r) (k_fn (φ r) + 1)) =
        fun r : ℕ => mkSpacetimePt4 (u₁_seq (φ r)) (γ_seq (φ r) (u₁_seq (φ r))) := by
      ext r μ
      rw [(hpoly (φ r)).2.2.1]
    rw [heq_z]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hu1_t.eventually (Metric.ball_mem_nhds u₁_star (half_pos hε)),
      hsp_t.eventually (Metric.ball_mem_nhds (γ_star u₁_star) (half_pos hε))] with r hr1 hr2
    rw [Real.dist_eq] at hr1
    rw [dist_eq_norm] at hr2 ⊢
    dsimp only [Function.comp_apply] at hr1 hr2
    dsimp only [z_star]
    have hle := sec3_mkSpacetimePt4_sub_norm_le_add
      (u₁_seq (φ r)) u₁_star (γ_seq (φ r) (u₁_seq (φ r))) (γ_star u₁_star)
    linarith
  have hz_star_not_Umid : z_star ∉ U_mid := by
    have hclosed : IsClosed U_midᶜ := hU_mid_open.isClosed_compl
    exact hclosed.mem_of_tendsto hz_exit_tend
      (Eventually.of_forall fun r => hz_exit_not_Umid (φ r))
  -- Yet `z_star ∈ S.truncSyncPast4 z_target ⊆ U_mid` by concatenating `γ_star` with `γ_hi`!
  have hγst_P : IsSyncTimeCausalCurve4 T.g_sync S.P u₁_star (z_bad 0) γ_star := by
    rw [hu2_eq] at hγst_causal
    exact ⟨hγst_causal.le_u,
      fun u hu => hW_sub_P (hU_sub_W (hKi_sub_U (hγst_causal.maps_to u hu))),
      hγst_causal.lipschitz, hγst_causal.ae_spatial_speed⟩
  obtain ⟨hγ_full, hfull_1, hfull_2⟩ :=
    hγst_P.trans hγ_hi_causal (hγ_u2_eq.trans hγ_hi_lo.symm)
  have hz_star_K0 : z_star ∈ S.truncSyncPast4 z_target := by
    rw [S.htruncPast_def z_target]
    have hu1_le_zbad : u₁_star ≤ z_bad 0 := hu2_eq ▸ hu12_st
    have hz0 : z_star 0 = u₁_star := rfl
    refine ⟨hγst_P.maps_to u₁_star ⟨le_rfl, hu1_le_zbad⟩, ?_, ?_,
      fun u => if u ≤ z_bad 0 then γ_star u else γ_hi u, ?_, ?_, ?_⟩
    · rw [hz0]; exact hu1_ge
    · rw [hz0]; exact le_trans hu1_le_zbad huz_le
    · rw [hz0]; exact hγ_full
    · rw [hz0, hfull_1 u₁_star ⟨le_rfl, hu1_le_zbad⟩]
      ext i; fin_cases i <;> rfl
    · rw [hfull_2 (z_target 0) ⟨huz_le, le_rfl⟩, hγ_hi_hi]
  exact hz_star_not_Umid (hK0_sub_Umid hz_star_K0)

private lemma synchronous_einstein_vacuum_uniqueness_on_truncPast_core
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {z_target : SpacetimePt4} (hz_target : z_target ∈ S.P) (huz_ge : S.u_slice ≤ z_target 0)
    {W_open : Set SpacetimePt4} (hW_open : IsOpen W_open)
    (hK0_sub : S.truncSyncPast4 z_target ⊆ W_open)
    {g₂ : Sym2Field4}
    (hg₂_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₂ z μ ν) W_open)
    (hg₂_vac : SatisfiesEinsteinVacuum4 g₂ W_open)
    (hg₂_sync : ∀ z ∈ W_open, g₂ z 0 0 = -1 ∧
      ∀ i : Fin 3, g₂ z 0 (spatialIdx4 i) = 0 ∧ g₂ z (spatialIdx4 i) 0 = 0)
    {u_eq : ℝ} (hu_eq : S.u_slice < u_eq)
    (hg_eq_low : ∀ z ∈ W_open ∩ S.P, z 0 < u_eq → g₂ z = T.g_sync z) :
    z_target ∈ S.truncSyncPast4 z_target ∧
    ∀ z ∈ S.truncSyncPast4 z_target, g₂ z = T.g_sync z := by
  let W_ext : Set SpacetimePt4 := W_open ∩ S.P
  have hW_ext_open : IsOpen W_ext := hW_open.inter S.hP_open
  have hW_sub_open : W_ext ⊆ W_open := Set.inter_subset_left
  have hW_sub_P : W_ext ⊆ S.P := Set.inter_subset_right
  have hW_sub_sync : W_ext ⊆ T.U_sync := Subset.trans hW_sub_P S.hP_sub_sync
  have hK0_sub_Wext : S.truncSyncPast4 z_target ⊆ W_ext :=
    Set.subset_inter hK0_sub (S.htruncPast_sub_P z_target hz_target)
  obtain ⟨δ_W, U_mid, K_mid, K_inner, U_box, K_box, hδW_pos,
      hU_mid_open, _hKmid_comp, hKi_comp, hU_open, hKbox_comp,
      hz_in_K0, hK0_sub_Umid, hUmid_sub_Kmid, hKmid_sub_Ki,
      hKi_sub_U, hU_sub_Kbox, hKbox_sub_W, hKmid_ball, hlow_lt, hU_vert⟩ :=
    exists_vert_star_box_nhd S hz_target huz_ge hW_ext_open hK0_sub_Wext hu_eq
  have hU_sub_W : U_box ⊆ W_ext := Subset.trans hU_sub_Kbox hKbox_sub_W
  have hKbox_ne : K_box.Nonempty :=
    ⟨z_target, hU_sub_Kbox (hKi_sub_U (hKmid_sub_Ki (hUmid_sub_Kmid (hK0_sub_Umid hz_in_K0))))⟩
  have hg₁_cd_W : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T.g_sync z μ ν) W_ext :=
    fun μ ν => (T.hg_sync_cd μ ν).mono hW_sub_sync
  have hg₂_cd_W : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₂ z μ ν) W_ext :=
    fun μ ν => (hg₂_cd μ ν).mono hW_sub_open
  have hg₁_vac_W : SatisfiesEinsteinVacuum4 T.g_sync W_ext :=
    ⟨⟨fun p hp => T.hg_sync_vac.lorentzian.symm p (hW_sub_sync hp),
      fun p hp => T.hg_sync_vac.lorentzian.det_neg p (hW_sub_sync hp),
      fun p hp => T.hg_sync_vac.lorentzian.exists_timelike p (hW_sub_sync hp),
      fun p hp => T.hg_sync_vac.lorentzian.spatial_posDef p (hW_sub_sync hp)⟩,
     fun p hp => T.hg_sync_vac.ricci_eq_zero p (hW_sub_sync hp)⟩
  have hg₂_vac_W : SatisfiesEinsteinVacuum4 g₂ W_ext :=
    ⟨⟨fun p hp => hg₂_vac.lorentzian.symm p (hW_sub_open hp),
      fun p hp => hg₂_vac.lorentzian.det_neg p (hW_sub_open hp),
      fun p hp => hg₂_vac.lorentzian.exists_timelike p (hW_sub_open hp),
      fun p hp => hg₂_vac.lorentzian.spatial_posDef p (hW_sub_open hp)⟩,
     fun p hp => hg₂_vac.ricci_eq_zero p (hW_sub_open hp)⟩
  have hg₁_sync_W : ∀ z ∈ W_ext, T.g_sync z 0 0 = -1 ∧
      ∀ i : Fin 3, T.g_sync z 0 (spatialIdx4 i) = 0 ∧ T.g_sync z (spatialIdx4 i) 0 = 0 :=
    fun z hz => T.hg_sync_sync z (hW_sub_sync hz)
  have hg₂_sync_W : ∀ z ∈ W_ext, g₂ z 0 0 = -1 ∧
      ∀ i : Fin 3, g₂ z 0 (spatialIdx4 i) = 0 ∧ g₂ z (spatialIdx4 i) 0 = 0 :=
    fun z hz => hg₂_sync z (hW_sub_open hz)
  obtain ⟨E₁, E₂, hE₁_cd, hE₂_cd, hE_orth, hE_col0, hE_row0, hE_pd0, hE_eq_low⟩ :=
    exists_vertical_parallel_orthonormal_frames hW_ext_open hU_open hKbox_comp hKbox_ne
      hU_sub_Kbox hKbox_sub_W hδW_pos hlow_lt hU_vert
      hg₁_cd_W hg₂_cd_W hg₁_vac_W.lorentzian hg₂_vac_W.lorentzian
      hg₁_sync_W hg₂_sync_W hg_eq_low
  obtain ⟨C_div, J_tot, hC_div_pos, hJ_cd, hJ_causal, hJ_zero_imp, hJ_div, hJ_low⟩ :=
    exists_sync_vacuum_diff_causal_current hW_ext_open hU_open hKi_comp hKi_sub_U hU_sub_W
      hδW_pos hg₁_cd_W hg₂_cd_W hg₁_vac_W hg₂_vac_W hg₁_sync_W
      hE₁_cd hE₂_cd hE_orth hE_col0 (fun z hz a => (hE_row0 z hz a).1) hE_pd0 hE_eq_low
      (fun z hz hlt => hg_eq_low z (hU_sub_W hz)
        (hlow_lt z hz (lt_trans hlt (by linarith only [hδW_pos]))))
  obtain ⟨M_dg, hM_dg_nn, hKmid_lip⟩ :=
    exists_spatial_block_lip_on_K_mid hU_open hKi_comp hKi_sub_U hU_sub_W hKmid_ball hg₁_cd_W
  have hJ0_on_K0 : ∀ z ∈ S.truncSyncPast4 z_target, J_tot z 0 = 0 :=
    zero_of_future_causal_linear_div_on_truncPast S hz_target hW_sub_P
      hU_mid_open hKi_comp hK0_sub_Umid hUmid_sub_Kmid hKmid_sub_Ki hKi_sub_U hU_sub_W
      hδW_pos hM_dg_nn hC_div_pos hKmid_lip hJ_causal hJ_low
      (fun {_z_b} hball hlip hJp {δ η} hδp hδW hδC hηl hηh =>
        single_step_backward_frozen_cone_pos hU_open hKi_sub_U hU_sub_W hM_dg_nn hC_div_pos
          hg₁_vac_W.lorentzian hg₁_sync_W (fun z hz => T.hg_sync_near_mink z (hW_sub_sync hz))
          hJ_cd hJ_causal hJ_div hball hlip hJp hδp hδW hδC hηl hηh)
  refine ⟨hz_in_K0, fun z hz => ?_⟩
  exact hJ_zero_imp z (hKi_sub_U (hKmid_sub_Ki (hUmid_sub_Kmid (hK0_sub_Umid hz)))) (hJ0_on_K0 z hz)

/-- **Parallel-Tetrad Bianchi Hyperbolic Uniqueness on `truncSyncPast4`
(`synchronous_einstein_vacuum_uniqueness_on_truncPast`)**:
Let `S : ThickenedSyncPatchData4 dev R Λ Φ W A D T` be the thickened synchronous tip patch, let
`z_target ∈ S.P` satisfy `S.u_slice ≤ z_target 0`, and let `g₂` be any `C^∞` synchronous Einstein
vacuum metric on an open set `W_open ⊇ S.truncSyncPast4 z_target` agreeing with `T.g_sync` on
`{z ∈ W_open ∩ S.P | z 0 < u_eq}` for some `u_eq > S.u_slice`. Then `g₂ = T.g_sync` across all of
`S.truncSyncPast4 z_target` and throughout an open metric ball `Metric.ball z_target δ_nhd ⊆ W_open ∩ S.P`. -/
theorem synchronous_einstein_vacuum_uniqueness_on_truncPast
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {z_target : SpacetimePt4} (hz_target : z_target ∈ S.P) (huz_ge : S.u_slice ≤ z_target 0)
    {W_open : Set SpacetimePt4} (hW_open : IsOpen W_open)
    (hK0_sub : S.truncSyncPast4 z_target ⊆ W_open)
    {g₂ : Sym2Field4}
    (hg₂_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₂ z μ ν) W_open)
    (hg₂_vac : SatisfiesEinsteinVacuum4 g₂ W_open)
    (hg₂_sync : ∀ z ∈ W_open, g₂ z 0 0 = -1 ∧
      ∀ i : Fin 3, g₂ z 0 (spatialIdx4 i) = 0 ∧ g₂ z (spatialIdx4 i) 0 = 0)
    {u_eq : ℝ} (hu_eq : S.u_slice < u_eq)
    (hg_eq_low : ∀ z ∈ W_open ∩ S.P, z 0 < u_eq → g₂ z = T.g_sync z) :
    (∀ z ∈ S.truncSyncPast4 z_target, g₂ z = T.g_sync z) ∧
    ∃ δ_nhd > 0, Metric.ball z_target δ_nhd ⊆ W_open ∩ S.P ∧
      ∀ z₁ ∈ Metric.ball z_target δ_nhd, g₂ z₁ = T.g_sync z₁ := by
  obtain ⟨hz_in_K0, hK0_eq⟩ :=
    synchronous_einstein_vacuum_uniqueness_on_truncPast_core S hz_target huz_ge
      hW_open hK0_sub hg₂_cd hg₂_vac hg₂_sync hu_eq hg_eq_low
  let W_ext : Set SpacetimePt4 := W_open ∩ S.P
  have hW_ext_open : IsOpen W_ext := hW_open.inter S.hP_open
  have hK0_sub_Wext : S.truncSyncPast4 z_target ⊆ W_ext :=
    Set.subset_inter hK0_sub (S.htruncPast_sub_P z_target hz_target)
  obtain ⟨δ₁, hδ₁_pos, hball₁_P, hball₁_usc⟩ :=
    S.htruncPast_usc z_target hz_target W_ext hW_ext_open hK0_sub_Wext
  obtain ⟨δ₂, hδ₂_pos, hball₂_Wext⟩ :=
    Metric.isOpen_iff.mp hW_ext_open z_target (hK0_sub_Wext hz_in_K0)
  refine ⟨hK0_eq, min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_, ?_⟩
  · exact Subset.trans (Metric.ball_subset_ball (min_le_right _ _)) hball₂_Wext
  · intro z₁ hz₁
    have hz₁_1 : z₁ ∈ Metric.ball z_target δ₁ :=
      Metric.ball_subset_ball (min_le_left _ _) hz₁
    have hz₁_2 : z₁ ∈ Metric.ball z_target δ₂ :=
      Metric.ball_subset_ball (min_le_right _ _) hz₁
    by_cases huz₁ : S.u_slice ≤ z₁ 0
    · obtain ⟨hz₁_in, hz₁_eq⟩ :=
        synchronous_einstein_vacuum_uniqueness_on_truncPast_core S (hball₁_P hz₁_1) huz₁
          hW_open (Subset.trans (hball₁_usc z₁ hz₁_1) Set.inter_subset_left)
          hg₂_cd hg₂_vac hg₂_sync hu_eq hg_eq_low
      exact hz₁_eq z₁ hz₁_in
    · push Not at huz₁
      exact hg_eq_low z₁ (hball₂_Wext hz₁_2) (lt_trans huz₁ hu_eq)

end TruthMines.VacuumShrinkingEndContinuation
end
