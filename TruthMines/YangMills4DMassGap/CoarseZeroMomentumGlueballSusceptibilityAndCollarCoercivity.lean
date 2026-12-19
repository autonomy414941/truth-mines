module

public import TruthMines.YangMills4DMassGap.CoarseEffectiveRGCorrelatorFloorAndStepRatioBridge

/-!
# Exponentially Scale-Enhanced `Ω_N(2^k / β²)` 4D-Volume-Uniform Coarse Zero-Momentum `0⁺⁺` Glueball Susceptibility, Four-Edge Rectangular Wilson-Loop Casimir Covariance, and All-Scale Weak-Coupling Strict Correlator Positivity

This module establishes **4D-volume-uniform (`M`-independent), `2^k`-perimeter-enhanced
`Ω_N(2^k / β²)` lower bounds on the coarse effective-RG zero-momentum `0⁺⁺` glueball
(`sliceZeroMomentumOctahedralClover 0`) susceptibility, positive-time temporal correlator drop, and
quarter-torus `2^k`-rung macroscopic slab collar fluctuation**, together with **all-scale (`∀ k : ℕ`)
weak-coupling (`2 ≤ β`) all-time (`∀ τ : ℕ`) strict positivity** of the coarse zero-momentum `0⁺⁺`
glueball correlator:

1. **Orientation-Reversal Symmetry, Four-Edge `HasSingleLinkCasimirEigen`, and Exact
   Dyson–Schwinger Casimir-Kernel Covariance of Arbitrary-Size Rectangular Wilson Loops**
   (`planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance`):
   - Proves exact group-inversion symmetry
     `planarRectLoopHolonomy x₀ ν μ T R U = (planarRectLoopHolonomy x₀ μ ν R T U)⁻¹` and
     `planarRectWilsonLoopRe x₀ ν μ T R U = planarRectWilsonLoopRe x₀ μ ν R T U`, upgrading
     `HasSingleLinkCasimirEigen` with eigenvalue `-((N² - 1) / N)` symmetrically across **all four
     perimeter edges** (bottom, right, top, and left) of every `R × T` rectangular Wilson loop
     `planarRectWilsonLoopRe x₀ μ ν R T` (`1 ≤ N`, `μ ≠ ν`, `1 ≤ R < L μ`, `1 ≤ T < L ν`);
   - Establishes the general `C²` Dyson–Schwinger Casimir-kernel covariance law
     `wilsonCovariance N L β F (dsCasimirKernel β e₀) = c * wilsonExpectation N L β F` for every
     `HasSingleLinkCasimirEigen hN1 e₀ c F` (`∀ α, 2 ≤ L α`), exact vanishing
     `wilsonCovariance N L β F (dsCasimirKernel β e₀) = 0` for every `e₀`-independent continuous
     observable `F`, and constructive multi-plane alignment
     `1 / 2 ≤ wilsonExpectation N (rgScaleLattice k M) β (planarRectWilsonLoopRe x₀ μ ν (2^k) (2^k))`
     plus quadratic concentration
     `wilsonExpectation N (rgScaleLattice k M) β (fun U => (planarRectWilsonLoopRe x₀ μ ν (2^k) (2^k) U - 1)²) ≤ (2 * 256^k * exp(stage1CancelRate N)) / β²`
     across **all** `μ < ν` (`μ, ν : Fin 4`) and **all** `k : ℕ` under
     `constructiveMultiscaleThreshold N k ≤ β`.

2. **Exponentially Scale-Enhanced `Ω_N(2^k / β²)` 4D-Volume-Uniform Coarse Zero-Momentum `0⁺⁺`
   Glueball Susceptibility, `β²`-Cancelled Multiplicative Positive-Time Contraction, and
   Quarter-Torus `2^k`-Rung Macroscopic Slab Collar Coercivity**
   (`coarseZeroMomentumGlueball_2pow_susceptibility_and_collarCoercivity`):
   - Evaluates the exact all-scale (`∀ k : ℕ`), all-coupling (`∀ β : ℝ`) 4-plaquette Dyson–Schwinger
     Casimir covariance of `O_zm ∘ pureRGDecimate k` (`O_zm := sliceZeroMomentumOctahedralClover 0`)
     along every `t = 0` `1`-axis backbone fine link
     `e(y, s) := (shiftSiteN (embedRGScaleSite k (embedZeroSliceSite y)) 1 s, 1)`, and proves that
     for `1 ≤ k` all `2^k · (M_1 M_2 M_3)` such links are pairwise distinct and pairwise
     plaquette-disjoint (`sharedIncidentPlaquettes e₁ e₂ = ∅` via mod-`2` sublattice parity);
   - Applies `pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div` across all
     `2^k · (M_1 M_2 M_3)` links (`2 ≤ N`, `1 ≤ k`, `M α = 2 · M_half α`, `2 ≤ M_half α`,
     `constructiveMultiscaleThreshold N k ≤ β`, `∀ i : Fin 3, Real.log β ≤ rgScaleLattice k M i.succ`),
     cancelling `M_1 M_2 M_3` identically to prove:
     - `((2^k : ℕ) : ℝ) * ((N² - 1) / (648 N² β²)) ≤ ⟨((O_zm ∘ pureRGDecimate k) - foldedTransfer (2^k M_half 0) 0 β (O_zm ∘ pureRGDecimate k))²⟩_β`,
     - `((2^k : ℕ) : ℝ) * ((N² - 1) / (1296 N² β²)) ≤ C^{w_k}_{O_zm}(0) - C^{w_k}_{O_zm}(τ)` for all
       `1 ≤ τ ≤ M 0 - 1`,
     - the two-sided coarse `0⁺⁺` susceptibility sandwich
       `((2^k : ℕ) : ℝ) * ((N² - 1) / (1296 N² β²)) ≤ Var_{w_k}(O_zm) ≤ ((M_1 M_2 M_3) * 2 * 256^k * exp(stage1CancelRate N)) / β²`,
     - exact `β²`-cancelled multiplicative coarse positive-time contraction
       `C^{w_k}_{O_zm}(τ) ≤ (1 - 2^k (N² - 1) / (2592 · 256^k exp(stage1CancelRate N) N² (M_1 M_2 M_3))) C^{w_k}_{O_zm}(0)`, and
     - on the quarter-torus (`M 0 = 4`, `rgScaleLattice k M 0 = 4 · 2^k`), the exact collar identity
       `∑_{r < 2^k} ⟨(T_zm r - T_zm (r + 1))²⟩_β = C^{w_k}_{O_zm}(0) - C^{w_k}_{O_zm}(2)` and
       4D-volume-uniform `Ω_N(2^k / β²)` macroscopic `2^k`-rung 3D spatial collar fluctuation floor.

3. **All-Scale (`∀ k : ℕ`) Weak-Coupling (`2 ≤ β`) All-Time (`∀ τ : ℕ`) Strict Positivity &
   Unconditional OS Step-Ratio Hierarchy of the Coarse Zero-Momentum `0⁺⁺` Glueball Correlator**
   (`coarseZeroMomentumGlueball_allScale_weakCoupling_allTime_positivity_and_hierarchy`):
   - Proves that across **every** dyadic scale depth `k : ℕ` (`2 ≤ N`, `M 0 = 2 * M₀`, `2 ≤ M₀`,
     `∀ α, 2 ≤ M α`, `2 ≤ β`), `O_zm ∘ pureRGDecimate k` is non-constant (`0 < Var_{w_k}(O_zm)`)
     and satisfies `0 < sliceConnectedCorrelator N (rgScaleLattice k M) β (O_zm ∘ pureRGDecimate k) 1`
     via square-free `SU(N)` matrix-entry monomial Bochner transfer (`restPair_one_monomial_sq_le_bochner`),
     establishing **strict positivity `0 < weightedConnectedCorrelator wk O_zm τ` across all `k : ℕ`
     and all coarse integer times `τ : ℕ`**, unconditional midpoint turnaround
     `1 ≤ C^{w_k}_{O_zm}(M₀ + 1) / C^{w_k}_{O_zm}(M₀)`, and strict consecutive step-ratio
     monotonicity `0 < C_c 1 / C_c 0 ≤ C_c (τ₁ + 1) / C_c τ₁ ≤ C_c (τ₂ + 1) / C_c τ₂ ≤ 1`
     (`0 ≤ τ₁ ≤ τ₂ < M₀`).
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix BigOperators

/-! ## Section 1: Four-Edge Rectangular Wilson-Loop Casimir Eigenvalue Symmetry & Exact
Dyson–Schwinger Casimir-Kernel Covariance -/

private theorem continuous_const_mul_fn_m47
    {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => c * f x) :=
  continuous_const.mul hf

private theorem continuous_add_fn_m47
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x + g x) :=
  continuous_add.comp (hf.prodMk hg)

private theorem continuous_sub_fn_m47
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x - g x) :=
  continuous_sub.comp (hf.prodMk hg)

private theorem continuous_mul_fn_m47
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x * g x) :=
  continuous_mul.comp (hf.prodMk hg)

private theorem continuous_sq_fn_m47
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => (f x) ^ 2) :=
  (continuous_pow 2).comp hf

private theorem wilsonExpectation_sub_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U - g U) =
      wilsonExpectation N L β f - wilsonExpectation N L β g := by
  have hpt : (fun U => f U - g U) = fun U => f U + (-1 : ℝ) * g U := by
    funext U; ring
  rw [hpt, wilsonExpectation_add β hf (continuous_const_mul_fn_m47 (-1) hg),
    wilsonExpectation_const_mul β (-1) g]
  ring

private theorem wilsonExpectation_finset_sum_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {ι : Type*} (s : Finset ι) (F : ι → GaugeConfig N L → ℝ)
    (hFc : ∀ i ∈ s, Continuous (F i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, F i U) =
      ∑ i ∈ s, wilsonExpectation N L β (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold wilsonExpectation
      simp
  | insert a s ha ih =>
      have hpt : (fun U => ∑ i ∈ insert a s, F i U) =
          fun U => F a U + ∑ i ∈ s, F i U := by
        funext U; exact Finset.sum_insert ha
      rw [hpt,
        wilsonExpectation_add β (hFc a (Finset.mem_insert_self a s))
          (continuous_finsetSum s fun i hi => hFc i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha,
        ih (fun i hi => hFc i (Finset.mem_insert_of_mem hi))]

private theorem planarRectLoopHolonomy_swap_eq_inv_m47
    {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) (U : GaugeConfig N L) :
    planarRectLoopHolonomy x₀ ν μ T R U = (planarRectLoopHolonomy x₀ μ ν R T U)⁻¹ := by
  unfold planarRectLoopHolonomy
  group

private theorem sun_inv_trace_re_eq_m47 {N : ℕ} (W : SUN N) :
    (W⁻¹).1.trace.re = W.1.trace.re := by
  have hu : W.1 * star W.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.mp ((Matrix.mem_specialUnitaryGroup_iff.mp W.2).1)
  have hinv : (W⁻¹).1 * W.1 = 1 := by
    change (W⁻¹ * W).1 = (1 : SUN N).1
    rw [inv_mul_cancel]
  have hmat : (W⁻¹).1 = star W.1 := by
    calc (W⁻¹).1 = (W⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = (W⁻¹).1 * (W.1 * star W.1) := by rw [hu]
      _ = ((W⁻¹).1 * W.1) * star W.1 := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * star W.1 := by rw [hinv]
      _ = star W.1 := Matrix.one_mul _
  rw [hmat]
  unfold Matrix.trace Matrix.diag
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.star_apply]

private theorem planarRectWilsonLoopRe_swap_m47
    {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) (U : GaugeConfig N L) :
    planarRectWilsonLoopRe x₀ ν μ T R U = planarRectWilsonLoopRe x₀ μ ν R T U := by
  unfold planarRectWilsonLoopRe
  rw [planarRectLoopHolonomy_swap_eq_inv_m47, sun_inv_trace_re_eq_m47]

private theorem hasDerivAt_re_trace_unitaryExpCurve_m47 {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s => ((TruthMines.Core.unitaryExpCurve W B s).trace).re)
      (-((B * TruthMines.Core.unitaryExpCurve W B t).trace).im) t := by
  have hsum : (fun s => ((TruthMines.Core.unitaryExpCurve W B s).trace).re) =
      fun s => ∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B s i i).re) := by
    funext s
    change Complex.reAddGroupHom (∑ i : Fin N, TruthMines.Core.unitaryExpCurve W B s i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [hsum]
  have hd : HasDerivAt
      (fun s => ∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B s i i).re))
      (∑ i : Fin N, ((Complex.I * (TruthMines.Core.unitaryExpCurve W B t * B) i i).re)) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (TruthMines.Core.hasDerivAt_unitaryExpCurve_entry W B i i t)
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul] using h1
  convert hd using 1
  have htr : (B * TruthMines.Core.unitaryExpCurve W B t).trace =
      (TruthMines.Core.unitaryExpCurve W B t * B).trace := Matrix.trace_mul_comm _ _
  rw [htr]
  have him : ((TruthMines.Core.unitaryExpCurve W B t * B).trace).im =
      ∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B t * B) i i).im := by
    change Complex.imAddGroupHom (∑ i : Fin N, (TruthMines.Core.unitaryExpCurve W B t * B) i i) = _
    exact map_sum Complex.imAddGroupHom _ _
  rw [him, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]

private theorem hasDerivAt_im_trace_B_mul_unitaryExpCurve_m47 {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s => ((B * TruthMines.Core.unitaryExpCurve W B s).trace).im)
      (((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace).re t := by
  have hsum : (fun s => ((B * TruthMines.Core.unitaryExpCurve W B s).trace).im) =
      fun s => ∑ i : Fin N, ∑ j : Fin N, (B i j * TruthMines.Core.unitaryExpCurve W B s j i).im := by
    funext s
    change Complex.imAddGroupHom
        (∑ i : Fin N, ∑ j : Fin N, B i j * TruthMines.Core.unitaryExpCurve W B s j i) = _
    rw [map_sum Complex.imAddGroupHom]
    exact Finset.sum_congr rfl fun i _ => map_sum Complex.imAddGroupHom _ _
  rw [hsum]
  have hd : HasDerivAt
      (fun s => ∑ i : Fin N, ∑ j : Fin N, (B i j * TruthMines.Core.unitaryExpCurve W B s j i).im)
      (∑ i : Fin N, ∑ j : Fin N,
        (B i j * (Complex.I * (TruthMines.Core.unitaryExpCurve W B t * B) j i)).im) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      ((TruthMines.Core.hasDerivAt_unitaryExpCurve_entry W B j i t).const_mul (B i j))
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul] using h1
  convert hd using 1
  have htr : ((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace =
      (B * (TruthMines.Core.unitaryExpCurve W B t * B)).trace := by
    calc ((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace
        = ((B * B) * TruthMines.Core.unitaryExpCurve W B t).trace := by rw [sq]
      _ = (B * (B * TruthMines.Core.unitaryExpCurve W B t)).trace := by rw [Matrix.mul_assoc]
      _ = ((B * TruthMines.Core.unitaryExpCurve W B t) * B).trace := Matrix.trace_mul_comm _ _
      _ = (B * (TruthMines.Core.unitaryExpCurve W B t * B)).trace := by rw [Matrix.mul_assoc]
  rw [htr]
  have hre : (B * (TruthMines.Core.unitaryExpCurve W B t * B)).trace.re =
      ∑ i : Fin N, ∑ j : Fin N, (B i j * (TruthMines.Core.unitaryExpCurve W B t * B) j i).re := by
    change Complex.reAddGroupHom
        (∑ i : Fin N, ∑ j : Fin N, B i j * (TruthMines.Core.unitaryExpCurve W B t * B) j i) = _
    rw [map_sum Complex.reAddGroupHom]
    exact Finset.sum_congr rfl fun i _ => map_sum Complex.reAddGroupHom _ _
  rw [hre]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hmul : B i j * (Complex.I * (TruthMines.Core.unitaryExpCurve W B t * B) j i) =
      Complex.I * (B i j * (TruthMines.Core.unitaryExpCurve W B t * B) j i) := by ring
  rw [hmul, Complex.mul_im]
  simp

private theorem hasSingleLinkC2Deriv_rootedLoopRe_m47
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {F : GaugeConfig N L → ℝ} {H : GaugeConfig N L → SUN N}
    (hF : Continuous F) (hH : Continuous H)
    (hF_repr : ∀ (U : GaugeConfig N L) (V : SUN N),
      F (singleLinkMultiplier e₀ V * U) = (((H U).1 * V.1).trace.re) / (N : ℝ)) :
    HasSingleLinkCasimirEigen hN e₀ (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) F := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  let F1 : (Fin N × Fin N) → ℝ → GaugeConfig N L → ℝ := fun α t U =>
    -(((suGenerator N α) *
        TruthMines.Core.unitaryExpCurve (H U).1 (suGenerator N α) t).trace.im) / (N : ℝ)
  let F2 : (Fin N × Fin N) → ℝ → GaugeConfig N L → ℝ := fun α t U =>
    -((((suGenerator N α) ^ 2) *
        TruthMines.Core.unitaryExpCurve (H U).1 (suGenerator N α) t).trace.re) / (N : ℝ)
  refine ⟨F1, F2, fun α => ?_, fun U => ?_⟩
  · set B : Matrix (Fin N) (Fin N) ℂ := suGenerator N α
    have hBH : B.IsHermitian := suGenerator_isHermitian N α
    have hBtr : B.trace = 0 := suGenerator_trace_eq_zero hN α
    have hF1_cont : ∀ t : ℝ, Continuous (F1 α t) := by
      intro t; dsimp only [F1]
      refine (Continuous.neg ?_).div_const _
      have hc : Continuous (fun U : GaugeConfig N L =>
          B * TruthMines.Core.unitaryExpCurve (H U).1 B t) :=
        continuous_const.matrix_mul (hH.subtype_val.matrix_mul continuous_const)
      unfold Matrix.trace Matrix.diag
      refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
      have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
        exact (continuous_apply a).comp (continuous_apply a)
      exact he.comp hc
    have hF2_cont : ∀ t : ℝ, Continuous (F2 α t) := by
      intro t; dsimp only [F2]
      refine (Continuous.neg ?_).div_const _
      have hc : Continuous (fun U : GaugeConfig N L =>
          B ^ 2 * TruthMines.Core.unitaryExpCurve (H U).1 B t) :=
        continuous_const.matrix_mul (hH.subtype_val.matrix_mul continuous_const)
      unfold Matrix.trace Matrix.diag
      refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
      have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
        exact (continuous_apply a).comp (continuous_apply a)
      exact he.comp hc
    have hF1_bdd : ∃ C1 : ℝ, ∀ t U, |F1 α t U| ≤ C1 := by
      let MB : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖
      refine ⟨MB / (N : ℝ), fun t U => ?_⟩
      dsimp only [F1]
      rw [abs_div, abs_neg, Nat.abs_cast]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hNr_pos)
      have hU : TruthMines.Core.unitaryExpCurve (H U).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Submonoid.mul_mem _ ((Matrix.mem_specialUnitaryGroup_iff.mp (H U).2).1)
          (TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t)
      calc |((B * TruthMines.Core.unitaryExpCurve (H U).1 B t).trace).im|
          ≤ ‖(B * TruthMines.Core.unitaryExpCurve (H U).1 B t).trace‖ :=
            Complex.abs_im_le_norm _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N,
              ‖B i j * TruthMines.Core.unitaryExpCurve (H U).1 B t j i‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            change ‖∑ j : Fin N, B i j * TruthMines.Core.unitaryExpCurve (H U).1 B t j i‖ ≤ _
            exact norm_sum_le _ _
        _ ≤ MB := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hU j i)
    have hF2_bdd : ∃ C2 : ℝ, ∀ t U, |F2 α t U| ≤ C2 := by
      let MB2 : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖(B ^ 2) i j‖
      refine ⟨MB2 / (N : ℝ), fun t U => ?_⟩
      dsimp only [F2]
      rw [abs_div, abs_neg, Nat.abs_cast]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hNr_pos)
      have hU : TruthMines.Core.unitaryExpCurve (H U).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Submonoid.mul_mem _ ((Matrix.mem_specialUnitaryGroup_iff.mp (H U).2).1)
          (TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t)
      calc |(((B ^ 2) * TruthMines.Core.unitaryExpCurve (H U).1 B t).trace).re|
          ≤ ‖((B ^ 2) * TruthMines.Core.unitaryExpCurve (H U).1 B t).trace‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N,
              ‖(B ^ 2) i j * TruthMines.Core.unitaryExpCurve (H U).1 B t j i‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            change ‖∑ j : Fin N, (B ^ 2) i j * TruthMines.Core.unitaryExpCurve (H U).1 B t j i‖ ≤ _
            exact norm_sum_le _ _
        _ ≤ MB2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hU j i)
    refine
      { cont_F := hF
        cont_F1 := hF1_cont
        cont_F2 := hF2_cont
        bdd_F1 := hF1_bdd
        bdd_F2 := hF2_bdd
        deriv_F := fun U t => ?_
        deriv_F1 := fun U t => ?_ }
    · have hfn : (fun s => F (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * U)) =
          fun s => ((TruthMines.Core.unitaryExpCurve (H U).1 B s).trace.re) / (N : ℝ) := by
        funext s; exact hF_repr U (sunExp B hBH hBtr s)
      rw [hfn]
      exact (hasDerivAt_re_trace_unitaryExpCurve_m47 (H U).1 B t).div_const (N : ℝ)
    · dsimp only [F1, F2]
      exact ((hasDerivAt_im_trace_B_mul_unitaryExpCurve_m47 (H U).1 B t).neg).div_const (N : ℝ)
  · dsimp only [F2]
    have hsum :
        (∑ α : Fin N × Fin N,
          -(((suGenerator N α ^ 2 *
              TruthMines.Core.unitaryExpCurve (H U).1 (suGenerator N α) 0).trace.re) /
            (N : ℝ))) =
          -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) * (((H U).1.trace.re) / (N : ℝ)) := by
      simp_rw [TruthMines.Core.unitaryExpCurve_zero, Finset.sum_neg_distrib,
        ← Finset.sum_div]
      have hre : (∑ α : Fin N × Fin N, ((suGenerator N α ^ 2 * (H U).1).trace).re) =
          ((∑ α : Fin N × Fin N, suGenerator N α ^ 2 * (H U).1).trace).re := by
        rw [← Complex.re_sum, ← Matrix.trace_sum]
      rw [hre, ← Finset.sum_mul, sum_suGenerator_sq hN, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hNr]; ring
    have h1 := hF_repr U 1
    have hmult1 : singleLinkMultiplier (N := N) e₀ 1 * U = U := by
      funext e
      simp only [Pi.mul_apply, singleLinkMultiplier]
      by_cases h : e = e₀
      · subst h; simp
      · simp [h]
    rw [hmult1] at h1
    have hmat1 : (((H U).1 * (1 : SUN N).1).trace.re) / (N : ℝ) =
        (((H U).1.trace.re) / (N : ℝ)) := by
      change (((H U).1 * 1).trace.re) / (N : ℝ) = _
      rw [Matrix.mul_one]
    rw [hmat1] at h1
    have hneg_sum :
        (∑ α : Fin N × Fin N,
          -((suGenerator N α ^ 2 *
              TruthMines.Core.unitaryExpCurve (H U).1 (suGenerator N α) 0).trace.re) /
            (N : ℝ)) =
        ∑ α : Fin N × Fin N,
          -(((suGenerator N α ^ 2 *
              TruthMines.Core.unitaryExpCurve (H U).1 (suGenerator N α) 0).trace.re) /
            (N : ℝ)) :=
      Finset.sum_congr rfl fun _ _ => neg_div _ _
    rw [hneg_sum, hsum, ← h1]

private theorem shiftSiteN_coord_self_m47 {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (m : ℕ) :
    shiftSiteN x μ m μ = x μ + (m : ZMod (L μ)) := by
  induction m with
  | zero => simp [shiftSiteN]
  | succ n ih =>
      change shiftSite (shiftSiteN x μ n) μ μ = _
      simp [shiftSite, ih, Nat.cast_add, add_assoc]

private theorem shiftSiteN_coord_other_m47 {L : Fin 4 → ℕ}
    (x : Site4D L) (μ ν : Fin 4) (h : ν ≠ μ) (m : ℕ) :
    shiftSiteN x μ m ν = x ν := by
  induction m with
  | zero => rfl
  | succ n ih =>
      change shiftSite (shiftSiteN x μ n) μ ν = _
      simp [shiftSite, h, ih]

private theorem shiftSiteN_add_m47 {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (a b : ℕ) :
    shiftSiteN (shiftSiteN x μ a) μ b = shiftSiteN x μ (a + b) := by
  induction b with
  | zero => rfl
  | succ n ih =>
      change shiftSite (shiftSiteN (shiftSiteN x μ a) μ n) μ =
        shiftSite (shiftSiteN x μ (a + n)) μ
      rw [ih]

private theorem lineHolonomy_add_m47 {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (a b : ℕ) (U : GaugeConfig N L) :
    lineHolonomy x μ (a + b) U =
      lineHolonomy x μ a U * lineHolonomy (shiftSiteN x μ a) μ b U := by
  induction b with
  | zero => simp [lineHolonomy]
  | succ n ih =>
      change lineHolonomy x μ (a + n) U * U (shiftSiteN x μ (a + n), μ) =
        lineHolonomy x μ a U *
          (lineHolonomy (shiftSiteN x μ a) μ n U * U (shiftSiteN (shiftSiteN x μ a) μ n, μ))
      rw [ih, shiftSiteN_add_m47, mul_assoc]

private theorem lineHolonomy_split_at_m47 {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) {m k : ℕ} (hk : k < m) (U : GaugeConfig N L) :
    lineHolonomy x μ m U =
      lineHolonomy x μ k U * U (shiftSiteN x μ k, μ) *
        lineHolonomy (shiftSiteN x μ (k + 1)) μ (m - k - 1) U := by
  have hm : m = (k + 1) + (m - k - 1) := by omega
  conv_lhs => rw [hm]
  rw [lineHolonomy_add_m47, lineHolonomy]

private theorem lineHolonomy_singleLinkMultiplier_of_ne_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x : Site4D L) (μ : Fin 4) (m : ℕ) (e₀ : Link4D L) (V : SUN N) (U : GaugeConfig N L)
    (hne : ∀ j : ℕ, j < m → (shiftSiteN x μ j, μ) ≠ e₀) :
    lineHolonomy x μ m (singleLinkMultiplier e₀ V * U) = lineHolonomy x μ m U := by
  induction m with
  | zero => rfl
  | succ n ih =>
      simp only [lineHolonomy]
      rw [ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))]
      have hn : (shiftSiteN x μ n, μ) ≠ e₀ := hne n (Nat.lt_succ_self n)
      simp only [Pi.mul_apply, singleLinkMultiplier, hn, ↓reduceIte, one_mul]

private theorem lineHolonomy_update_of_ne_m47
    {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (m : ℕ) (e₀ : Link4D L) (V : SUN N) (U : GaugeConfig N L)
    (hne : ∀ j : ℕ, j < m → (shiftSiteN x μ j, μ) ≠ e₀) :
    lineHolonomy x μ m (Function.update U e₀ V) = lineHolonomy x μ m U := by
  induction m with
  | zero => rfl
  | succ n ih =>
      simp only [lineHolonomy]
      rw [ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))]
      rw [Function.update_of_ne (hne n (Nat.lt_succ_self n))]

private theorem zmod_natCast_ne_of_lt_m47 {n a b : ℕ} [NeZero n]
    (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  intro heq
  have h1 : a % n = b % n := (ZMod.natCast_eq_natCast_iff' a b n).mp heq
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact hne h1

private theorem planarRectWilsonLoopRe_hasCasimirEigen_bottom_m47
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (hRL : R < L μ) (hT1 : 1 ≤ T) (hTL : T < L ν) {s : ℕ} (hs : s < R) :
    HasSingleLinkCasimirEigen hN (shiftSiteN x₀ μ s, μ) (-(((N : ℝ) ^ 2 - 1) / (N : ℝ)))
      (planarRectWilsonLoopRe x₀ μ ν R T) := by
  set e₀ : Link4D L := (shiftSiteN x₀ μ s, μ)
  let A : GaugeConfig N L → SUN N := fun U => lineHolonomy x₀ μ s U
  let C : GaugeConfig N L → SUN N := fun U =>
    lineHolonomy (shiftSiteN x₀ μ (s + 1)) μ (R - s - 1) U *
      lineHolonomy (shiftSiteN x₀ μ R) ν T U *
      (lineHolonomy (shiftSiteN x₀ ν T) μ R U)⁻¹ *
      (lineHolonomy x₀ ν T U)⁻¹
  let H : GaugeConfig N L → SUN N := fun U => U e₀ * C U * A U
  have hA_indep : ∀ (U : GaugeConfig N L) (V : SUN N),
      A (singleLinkMultiplier e₀ V * U) = A U := by
    intro U V; dsimp only [A]
    refine lineHolonomy_singleLinkMultiplier_of_ne_m47 x₀ μ s e₀ V U fun j hj heq => ?_
    have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
    simp only [e₀, shiftSiteN_coord_self_m47, add_right_inj] at hcoord
    exact zmod_natCast_ne_of_lt_m47 (by omega) (by omega) (by omega) hcoord
  have hC_indep : ∀ (U : GaugeConfig N L) (V : SUN N),
      C (singleLinkMultiplier e₀ V * U) = C U := by
    intro U V; dsimp only [C]
    have h1 : lineHolonomy (shiftSiteN x₀ μ (s + 1)) μ (R - s - 1)
          (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ μ (s + 1)) μ (R - s - 1) U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_m47 _ μ _ e₀ V U fun j hj heq => ?_
      have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
      simp only [e₀, shiftSiteN_coord_self_m47] at hcoord
      have hcoord' : ((s + 1 + j : ℕ) : ZMod (L μ)) = (s : ZMod (L μ)) := by
        have h1' : x₀ μ + ((s + 1 + j : ℕ) : ZMod (L μ)) = x₀ μ + (s : ZMod (L μ)) := by
          simpa [Nat.cast_add, add_assoc] using hcoord
        exact add_left_cancel h1'
      exact zmod_natCast_ne_of_lt_m47 (n := L μ) (by omega) (by omega) (by omega) hcoord'
    have h2 : lineHolonomy (shiftSiteN x₀ μ R) ν T (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ μ R) ν T U :=
      lineHolonomy_singleLinkMultiplier_of_ne_m47 _ ν T e₀ V U fun _ _ heq =>
        hμν.symm (congrArg Prod.snd heq)
    have h3 : lineHolonomy (shiftSiteN x₀ ν T) μ R (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ ν T) μ R U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_m47 _ μ R e₀ V U fun _ _ heq => ?_
      have hcoord := congrArg (fun l : Link4D L => l.1 ν) heq
      dsimp only [e₀] at hcoord
      rw [shiftSiteN_coord_other_m47 _ μ ν hμν.symm, shiftSiteN_coord_self_m47,
        shiftSiteN_coord_other_m47 x₀ μ ν hμν.symm] at hcoord
      have hT0 : (T : ZMod (L ν)) = 0 := by
        have := congrArg (fun z => z - x₀ ν) hcoord
        simpa using this
      exact zmod_natCast_ne_of_lt_m47 (n := L ν) (a := T) (b := 0) hTL (by omega) (by omega)
        (by simpa using hT0)
    have h4 : lineHolonomy x₀ ν T (singleLinkMultiplier e₀ V * U) = lineHolonomy x₀ ν T U :=
      lineHolonomy_singleLinkMultiplier_of_ne_m47 _ ν T e₀ V U fun _ _ heq =>
        hμν.symm (congrArg Prod.snd heq)
    rw [h1, h2, h3, h4]
  have hH_cont : Continuous H :=
    ((continuous_apply e₀).mul
      ((((continuous_lineHolonomy_p23 _ μ _).mul (continuous_lineHolonomy_p23 _ ν _)).mul
        (continuous_lineHolonomy_p23 _ μ _).inv).mul
        (continuous_lineHolonomy_p23 _ ν _).inv)).mul
      (continuous_lineHolonomy_p23 x₀ μ s)
  have hF_repr : ∀ (U : GaugeConfig N L) (V : SUN N),
      planarRectWilsonLoopRe x₀ μ ν R T (singleLinkMultiplier e₀ V * U) =
        (((H U).1 * V.1).trace.re) / (N : ℝ) := by
    intro U V
    unfold planarRectWilsonLoopRe planarRectLoopHolonomy
    congr 1; congr 1
    rw [lineHolonomy_split_at_m47 x₀ μ hs]
    have hA' := hA_indep U V
    have hC' := hC_indep U V
    have he₀_val : (singleLinkMultiplier e₀ V * U) e₀ = V * U e₀ := by
      simp [Pi.mul_apply, singleLinkMultiplier]
    have hgrp :
        lineHolonomy x₀ μ s (singleLinkMultiplier e₀ V * U) *
          (singleLinkMultiplier e₀ V * U) e₀ *
          lineHolonomy (shiftSiteN x₀ μ (s + 1)) μ (R - s - 1) (singleLinkMultiplier e₀ V * U) *
          lineHolonomy (shiftSiteN x₀ μ R) ν T (singleLinkMultiplier e₀ V * U) *
          (lineHolonomy (shiftSiteN x₀ ν T) μ R (singleLinkMultiplier e₀ V * U))⁻¹ *
          (lineHolonomy x₀ ν T (singleLinkMultiplier e₀ V * U))⁻¹ =
        A U * (V * U e₀) * C U := by
      rw [← hA', ← he₀_val, ← hC']; dsimp only [A, C]; group
    rw [hgrp]
    change ((A U).1 * (V.1 * (U e₀).1) * (C U).1).trace =
      (((U e₀).1 * (C U).1 * (A U).1) * V.1).trace
    calc ((A U).1 * (V.1 * (U e₀).1) * (C U).1).trace
        = ((A U).1 * V.1 * ((U e₀).1 * (C U).1)).trace := by simp only [Matrix.mul_assoc]
      _ = (((U e₀).1 * (C U).1) * ((A U).1 * V.1)).trace := Matrix.trace_mul_comm _ _
      _ = (((U e₀).1 * (C U).1 * (A U).1) * V.1).trace := by simp only [Matrix.mul_assoc]
  exact hasSingleLinkC2Deriv_rootedLoopRe_m47 hN e₀
    (continuous_planarRectWilsonLoopRe x₀ μ ν R T) hH_cont hF_repr

private theorem planarRectWilsonLoopRe_hasCasimirEigen_right_m47
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (hR1 : 1 ≤ R) (hRL : R < L μ) (hTL : T < L ν) {l : ℕ} (hl : l < T) :
    HasSingleLinkCasimirEigen hN (shiftSiteN (shiftSiteN x₀ μ R) ν l, ν)
      (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (planarRectWilsonLoopRe x₀ μ ν R T) := by
  set e₀ : Link4D L := (shiftSiteN (shiftSiteN x₀ μ R) ν l, ν)
  let A : GaugeConfig N L → SUN N := fun U =>
    lineHolonomy x₀ μ R U * lineHolonomy (shiftSiteN x₀ μ R) ν l U
  let C : GaugeConfig N L → SUN N := fun U =>
    lineHolonomy (shiftSiteN (shiftSiteN x₀ μ R) ν (l + 1)) ν (T - l - 1) U *
      (lineHolonomy (shiftSiteN x₀ ν T) μ R U)⁻¹ *
      (lineHolonomy x₀ ν T U)⁻¹
  let H : GaugeConfig N L → SUN N := fun U => U e₀ * C U * A U
  have hA_indep : ∀ (U : GaugeConfig N L) (V : SUN N),
      A (singleLinkMultiplier e₀ V * U) = A U := by
    intro U V; dsimp only [A]
    have h1 : lineHolonomy x₀ μ R (singleLinkMultiplier e₀ V * U) = lineHolonomy x₀ μ R U :=
      lineHolonomy_singleLinkMultiplier_of_ne_m47 _ μ R e₀ V U fun _ _ heq =>
        hμν (congrArg Prod.snd heq)
    have h2 : lineHolonomy (shiftSiteN x₀ μ R) ν l (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ μ R) ν l U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_m47 _ ν l e₀ V U fun j hj heq => ?_
      have hcoord := congrArg (fun link : Link4D L => link.1 ν) heq
      simp only [e₀, shiftSiteN_coord_self_m47, add_right_inj] at hcoord
      exact zmod_natCast_ne_of_lt_m47 (by omega) (by omega) (by omega) hcoord
    rw [h1, h2]
  have hC_indep : ∀ (U : GaugeConfig N L) (V : SUN N),
      C (singleLinkMultiplier e₀ V * U) = C U := by
    intro U V; dsimp only [C]
    have h1 : lineHolonomy (shiftSiteN (shiftSiteN x₀ μ R) ν (l + 1)) ν (T - l - 1)
          (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN (shiftSiteN x₀ μ R) ν (l + 1)) ν (T - l - 1) U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_m47 _ ν _ e₀ V U fun j hj heq => ?_
      have hcoord := congrArg (fun link : Link4D L => link.1 ν) heq
      simp only [e₀, shiftSiteN_coord_self_m47] at hcoord
      have hcoord' : ((l + 1 + j : ℕ) : ZMod (L ν)) = (l : ZMod (L ν)) := by
        have h1' : shiftSiteN x₀ μ R ν + ((l + 1 + j : ℕ) : ZMod (L ν)) =
            shiftSiteN x₀ μ R ν + (l : ZMod (L ν)) := by
          simpa [Nat.cast_add, add_assoc] using hcoord
        exact add_left_cancel h1'
      exact zmod_natCast_ne_of_lt_m47 (n := L ν) (by omega) (by omega) (by omega) hcoord'
    have h2 : lineHolonomy (shiftSiteN x₀ ν T) μ R (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ ν T) μ R U :=
      lineHolonomy_singleLinkMultiplier_of_ne_m47 _ μ R e₀ V U fun _ _ heq =>
        hμν (congrArg Prod.snd heq)
    have h3 : lineHolonomy x₀ ν T (singleLinkMultiplier e₀ V * U) = lineHolonomy x₀ ν T U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_m47 _ ν T e₀ V U fun _ _ heq => ?_
      have hcoord := congrArg (fun link : Link4D L => link.1 μ) heq
      dsimp only [e₀] at hcoord
      rw [shiftSiteN_coord_other_m47 x₀ ν μ hμν,
        shiftSiteN_coord_other_m47 (shiftSiteN x₀ μ R) ν μ hμν,
        shiftSiteN_coord_self_m47] at hcoord
      have hR0 : (R : ZMod (L μ)) = 0 := by
        have := congrArg (fun z => z - x₀ μ) hcoord.symm
        simpa using this
      exact zmod_natCast_ne_of_lt_m47 (n := L μ) (a := R) (b := 0) hRL (by omega) (by omega)
        (by simpa using hR0)
    rw [h1, h2, h3]
  have hH_cont : Continuous H :=
    ((continuous_apply e₀).mul
      (((continuous_lineHolonomy_p23 _ ν _).mul
        (continuous_lineHolonomy_p23 _ μ _).inv).mul
        (continuous_lineHolonomy_p23 _ ν _).inv)).mul
      ((continuous_lineHolonomy_p23 x₀ μ R).mul (continuous_lineHolonomy_p23 _ ν l))
  have hF_repr : ∀ (U : GaugeConfig N L) (V : SUN N),
      planarRectWilsonLoopRe x₀ μ ν R T (singleLinkMultiplier e₀ V * U) =
        (((H U).1 * V.1).trace.re) / (N : ℝ) := by
    intro U V
    unfold planarRectWilsonLoopRe planarRectLoopHolonomy
    congr 1; congr 1
    rw [lineHolonomy_split_at_m47 (shiftSiteN x₀ μ R) ν hl]
    have hA' := hA_indep U V
    have hC' := hC_indep U V
    have he₀_val : (singleLinkMultiplier e₀ V * U) e₀ = V * U e₀ := by
      simp [Pi.mul_apply, singleLinkMultiplier]
    have hgrp :
        lineHolonomy x₀ μ R (singleLinkMultiplier e₀ V * U) *
          (lineHolonomy (shiftSiteN x₀ μ R) ν l (singleLinkMultiplier e₀ V * U) *
            (singleLinkMultiplier e₀ V * U) e₀ *
            lineHolonomy (shiftSiteN (shiftSiteN x₀ μ R) ν (l + 1)) ν (T - l - 1)
              (singleLinkMultiplier e₀ V * U)) *
          (lineHolonomy (shiftSiteN x₀ ν T) μ R (singleLinkMultiplier e₀ V * U))⁻¹ *
          (lineHolonomy x₀ ν T (singleLinkMultiplier e₀ V * U))⁻¹ =
        A U * (V * U e₀) * C U := by
      rw [← hA', ← he₀_val, ← hC']; dsimp only [A, C]; group
    rw [hgrp]
    change ((A U).1 * (V.1 * (U e₀).1) * (C U).1).trace =
      (((U e₀).1 * (C U).1 * (A U).1) * V.1).trace
    calc ((A U).1 * (V.1 * (U e₀).1) * (C U).1).trace
        = ((A U).1 * V.1 * ((U e₀).1 * (C U).1)).trace := by simp only [Matrix.mul_assoc]
      _ = (((U e₀).1 * (C U).1) * ((A U).1 * V.1)).trace := Matrix.trace_mul_comm _ _
      _ = (((U e₀).1 * (C U).1 * (A U).1) * V.1).trace := by simp only [Matrix.mul_assoc]
  exact hasSingleLinkC2Deriv_rootedLoopRe_m47 hN e₀
    (continuous_planarRectWilsonLoopRe x₀ μ ν R T) hH_cont hF_repr

private theorem hasSingleLinkCasimirEigen_congr_m47
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (c : ℝ) {F G : GaugeConfig N L → ℝ}
    (hFG : ∀ U, F U = G U) (hF : HasSingleLinkCasimirEigen hN e₀ c F) :
    HasSingleLinkCasimirEigen hN e₀ c G := by
  have heq : F = G := funext hFG
  rwa [← heq]

private theorem planarRectWilsonLoopRe_hasCasimirEigen_top_m47
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (hRL : R < L μ) (hT1 : 1 ≤ T) (hTL : T < L ν) {s : ℕ} (hs : s < R) :
    HasSingleLinkCasimirEigen hN (shiftSiteN (shiftSiteN x₀ ν T) μ s, μ)
      (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (planarRectWilsonLoopRe x₀ μ ν R T) :=
  hasSingleLinkCasimirEigen_congr_m47 hN _ _
    (fun U => planarRectWilsonLoopRe_swap_m47 x₀ μ ν R T U)
    (planarRectWilsonLoopRe_hasCasimirEigen_right_m47 hN x₀ hμν.symm hT1 hTL hRL hs)

private theorem planarRectWilsonLoopRe_hasCasimirEigen_left_m47
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (hR1 : 1 ≤ R) (hRL : R < L μ) (hTL : T < L ν) {l : ℕ} (hl : l < T) :
    HasSingleLinkCasimirEigen hN (shiftSiteN x₀ ν l, ν)
      (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (planarRectWilsonLoopRe x₀ μ ν R T) :=
  hasSingleLinkCasimirEigen_congr_m47 hN _ _
    (fun U => planarRectWilsonLoopRe_swap_m47 x₀ μ ν R T U)
    (planarRectWilsonLoopRe_hasCasimirEigen_bottom_m47 hN x₀ hμν.symm hTL hR1 hRL hl)

private theorem continuous_actionFirstVar_m47 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun U : GaugeConfig N L => actionFirstVar β e₀ B U) := by
  unfold actionFirstVar
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have hc : Continuous (fun U : GaugeConfig N L => B * (rootedIncidentHolonomy U e₀ p).1) :=
    continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
  unfold Matrix.trace Matrix.diag
  refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
  have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
    exact (continuous_apply a).comp (continuous_apply a)
  exact he.comp hc

private theorem continuous_actionSecondVar_m47 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun U : GaugeConfig N L => actionSecondVar β e₀ B U) := by
  unfold actionSecondVar
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have hc : Continuous (fun U : GaugeConfig N L => B ^ 2 * (rootedIncidentHolonomy U e₀ p).1) :=
    continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
  unfold Matrix.trace Matrix.diag
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
  have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
    exact (continuous_apply a).comp (continuous_apply a)
  exact he.comp hc

private theorem wilsonCovariance_dsCasimirKernel_eq_expect_sub_update_m47
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    wilsonCovariance N L β F (dsCasimirKernel β e₀) =
      wilsonExpectation N L β
        (fun U => (F U - linkGibbsUpdate e₀ β F U) * dsCasimirKernel β e₀ U) := by
  unfold wilsonCovariance
  rw [wilsonExpectation_dsCasimirKernel_eq_zero hN hL β e₀]
  have hsplit1 : (fun U => (F U - wilsonExpectation N L β F) * (dsCasimirKernel β e₀ U - 0)) =
      fun U => F U * dsCasimirKernel β e₀ U -
        wilsonExpectation N L β F * dsCasimirKernel β e₀ U := by
    funext U; ring
  have hsplit2 : (fun U => (F U - linkGibbsUpdate e₀ β F U) * dsCasimirKernel β e₀ U) =
      fun U => F U * dsCasimirKernel β e₀ U -
        linkGibbsUpdate e₀ β F U * dsCasimirKernel β e₀ U := by
    funext U; ring
  have hFc : Continuous (fun U => F U * dsCasimirKernel β e₀ U) :=
    hF.mul (continuous_dsCasimirKernel β e₀)
  have hCc : Continuous
      (fun U : GaugeConfig N L => wilsonExpectation N L β F * dsCasimirKernel β e₀ U) :=
    continuous_const.mul (continuous_dsCasimirKernel β e₀)
  have hUc : Continuous (fun U => linkGibbsUpdate e₀ β F U * dsCasimirKernel β e₀ U) :=
    (continuous_linkGibbsUpdate e₀ β hF).mul (continuous_dsCasimirKernel β e₀)
  rw [hsplit1, hsplit2,
    wilsonExpectation_sub_m47 β hFc hCc,
    wilsonExpectation_sub_m47 β hFc hUc,
    wilsonExpectation_const_mul β (wilsonExpectation N L β F) (dsCasimirKernel β e₀),
    wilsonExpectation_dsCasimirKernel_eq_zero hN hL β e₀, mul_zero,
    wilsonExpectation_indep_mul_dsCasimirKernel_eq_zero hN hL β e₀
      (continuous_linkGibbsUpdate e₀ β hF)
      (fun U V => linkGibbsUpdate_update_self e₀ β F U V)]

private theorem wilsonCovariance_dsCasimirKernel_of_casimirEigen_m47
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L) (c : ℝ)
    {F : GaugeConfig N L → ℝ}
    (heig : HasSingleLinkCasimirEigen hN e₀ c F) :
    wilsonCovariance N L β F (dsCasimirKernel β e₀) =
      c * wilsonExpectation N L β F := by
  rcases heig with ⟨F1, F2, hC2, hsum⟩
  have hF_cont : Continuous F := (hC2 (⟨0, hN⟩, ⟨0, hN⟩)).cont_F
  have hQ_cont : Continuous (linkGibbsUpdate e₀ β F) := continuous_linkGibbsUpdate e₀ β hF_cont
  rw [wilsonCovariance_dsCasimirKernel_eq_expect_sub_update_m47 hN hL β e₀ hF_cont]
  have hpt :
      (fun U : GaugeConfig N L =>
        (F U - linkGibbsUpdate e₀ β F U) * dsCasimirKernel β e₀ U) =
      fun U => ∑ α : Fin N × Fin N,
        (F U - linkGibbsUpdate e₀ β F U) *
          ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
            actionSecondVar β e₀ (suGenerator N α) U) := by
    funext U; unfold dsCasimirKernel; rw [Finset.mul_sum]
  rw [hpt,
    wilsonExpectation_finset_sum_m47 β Finset.univ _
      (fun α _ => continuous_mul_fn_m47 (continuous_sub_fn_m47 hF_cont hQ_cont)
        (continuous_sub_fn_m47
          (continuous_sq_fn_m47 (continuous_actionFirstVar_m47 β e₀ (suGenerator N α)))
          (continuous_actionSecondVar_m47 β e₀ (suGenerator N α))))]
  have hds : ∀ α : Fin N × Fin N,
      wilsonExpectation N L β (fun U =>
        (F U - linkGibbsUpdate e₀ β F U) *
          ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
            actionSecondVar β e₀ (suGenerator N α) U)) =
        wilsonExpectation N L β (F2 α 0) := fun α =>
    (dysonSchwinger_general_C2_secondVar hL β e₀
      (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN α) (hC2 α)).symm
  simp_rw [hds]
  rw [← wilsonExpectation_finset_sum_m47 β Finset.univ (fun α => F2 α 0)
    (fun α _ => (hC2 α).cont_F2 0)]
  have hsum_fn : (fun U : GaugeConfig N L => ∑ α : Fin N × Fin N, F2 α 0 U) =
      fun U => c * F U := funext hsum
  rw [hsum_fn, wilsonExpectation_const_mul β c F]

private theorem wilsonCovariance_dsCasimirKernel_of_update_indep_m47
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (hind : ∀ (U : GaugeConfig N L) (V : SUN N), F (Function.update U e₀ V) = F U) :
    wilsonCovariance N L β F (dsCasimirKernel β e₀) = 0 := by
  unfold wilsonCovariance
  rw [wilsonExpectation_dsCasimirKernel_eq_zero hN hL β e₀]
  have hsplit : (fun U => (F U - wilsonExpectation N L β F) * (dsCasimirKernel β e₀ U - 0)) =
      fun U => F U * dsCasimirKernel β e₀ U -
        wilsonExpectation N L β F * dsCasimirKernel β e₀ U := by
    funext U; ring
  rw [hsplit,
    wilsonExpectation_sub_m47 β
      (continuous_mul_fn_m47 hF (continuous_dsCasimirKernel β e₀))
      (continuous_const_mul_fn_m47 _ (continuous_dsCasimirKernel β e₀)),
    wilsonExpectation_indep_mul_dsCasimirKernel_eq_zero hN hL β e₀ hF hind,
    wilsonExpectation_const_mul β (wilsonExpectation N L β F) (dsCasimirKernel β e₀),
    wilsonExpectation_dsCasimirKernel_eq_zero hN hL β e₀]
  ring

private theorem wilsonCovariance_add_left_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {F₁ F₂ K : GaugeConfig N L → ℝ}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (hK : Continuous K) :
    wilsonCovariance N L β (fun U => F₁ U + F₂ U) K =
      wilsonCovariance N L β F₁ K + wilsonCovariance N L β F₂ K := by
  unfold wilsonCovariance
  rw [wilsonExpectation_add β hF₁ hF₂]
  have hpt :
      (fun U : GaugeConfig N L =>
        (F₁ U + F₂ U - (wilsonExpectation N L β F₁ + wilsonExpectation N L β F₂)) *
          (K U - wilsonExpectation N L β K)) =
      fun U =>
        (F₁ U - wilsonExpectation N L β F₁) * (K U - wilsonExpectation N L β K) +
          (F₂ U - wilsonExpectation N L β F₂) * (K U - wilsonExpectation N L β K) := by
    funext U; ring
  rw [hpt]
  exact wilsonExpectation_add β
    ((hF₁.sub continuous_const).mul (hK.sub continuous_const))
    ((hF₂.sub continuous_const).mul (hK.sub continuous_const))

private theorem wilsonCovariance_const_mul_left_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (c : ℝ) (F K : GaugeConfig N L → ℝ) :
    wilsonCovariance N L β (fun U => c * F U) K =
      c * wilsonCovariance N L β F K := by
  unfold wilsonCovariance
  rw [wilsonExpectation_const_mul β c F]
  have hpt :
      (fun U : GaugeConfig N L =>
        (c * F U - c * wilsonExpectation N L β F) * (K U - wilsonExpectation N L β K)) =
      fun U => c * ((F U - wilsonExpectation N L β F) * (K U - wilsonExpectation N L β K)) := by
    funext U; ring
  rw [hpt, wilsonExpectation_const_mul]

private theorem wilsonCovariance_finset_sum_left_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {ι : Type*} (s : Finset ι) (F : ι → GaugeConfig N L → ℝ)
    (hFc : ∀ i ∈ s, Continuous (F i))
    {K : GaugeConfig N L → ℝ} (hK : Continuous K) :
    wilsonCovariance N L β (fun U => ∑ i ∈ s, F i U) K =
      ∑ i ∈ s, wilsonCovariance N L β (F i) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold wilsonCovariance wilsonExpectation
      simp
  | insert a s ha ih =>
      have hpt : (fun U => ∑ i ∈ insert a s, F i U) =
          fun U => F a U + ∑ i ∈ s, F i U := by
        funext U; exact Finset.sum_insert ha
      rw [hpt,
        wilsonCovariance_add_left_m47 β
          (hFc a (Finset.mem_insert_self a s))
          (continuous_finsetSum s fun i hi => hFc i (Finset.mem_insert_of_mem hi))
          hK,
        Finset.sum_insert ha,
        ih (fun i hi => hFc i (Finset.mem_insert_of_mem hi))]

private theorem axisLineHolonomy_eq_lineHolonomy_m47
    {N : ℕ} {L : Fin 4 → ℕ} (μ : Fin 4) (z : Site4D L) (U : GaugeConfig N L) (m : ℕ) :
    axisLineHolonomy μ z U m = lineHolonomy z μ m U := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hsite : Function.update z μ (z μ + (m : ZMod (L μ))) = shiftSiteN z μ m := by
        ext α
        by_cases hα : α = μ
        · subst hα; simp [shiftSiteN_coord_self_m47]
        · simp [Function.update_of_ne hα, shiftSiteN_coord_other_m47 _ μ α hα]
      change axisLineHolonomy μ z U m *
          U (Function.update z μ (z μ + (m : ZMod (L μ))), μ) =
        lineHolonomy z μ m U * U (shiftSiteN z μ m, μ)
      rw [ih, hsite]

private theorem coarseBlockPlaquetteHolonomy_eq_planarRectLoopHolonomy_m47
    {N : ℕ} {L : Fin 4 → ℕ} (μ ν : Fin 4) (b : ℕ) (x : Site4D L) (U : GaugeConfig N L) :
    coarseBlockPlaquetteHolonomy μ ν b x U = planarRectLoopHolonomy x μ ν b b U := by
  unfold coarseBlockPlaquetteHolonomy planarRectLoopHolonomy
  have hs1 : Function.update x μ (x μ + (b : ZMod (L μ))) = shiftSiteN x μ b := by
    ext α
    by_cases hα : α = μ
    · subst hα; simp [shiftSiteN_coord_self_m47]
    · simp [Function.update_of_ne hα, shiftSiteN_coord_other_m47 _ μ α hα]
  have hs2 : Function.update x ν (x ν + (b : ZMod (L ν))) = shiftSiteN x ν b := by
    ext α
    by_cases hα : α = ν
    · subst hα; simp [shiftSiteN_coord_self_m47]
    · simp [Function.update_of_ne hα, shiftSiteN_coord_other_m47 _ ν α hα]
  rw [hs1, hs2,
    axisLineHolonomy_eq_lineHolonomy_m47,
    axisLineHolonomy_eq_lineHolonomy_m47,
    axisLineHolonomy_eq_lineHolonomy_m47,
    axisLineHolonomy_eq_lineHolonomy_m47]

private theorem planarRect_2pow_alignment_and_sq_defect_m47
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {μ ν : Fin 4} (hμν : μ < ν)
    (x₀ : Site4D (rgScaleLattice k M)) :
    let Lk := rgScaleLattice k M
    let W := planarRectWilsonLoopRe (N := N) x₀ μ ν (2 ^ k) (2 ^ k)
    (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β W ∧
    wilsonExpectation N Lk β (fun U => (W U - 1) ^ 2) ≤
      (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  intro Lk W
  have hN1 : 1 ≤ N := by omega
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_wc : constructiveWeakCouplingThreshold N ≤ β :=
    le_trans (le_max_left _ _) hβ_thr
  have hβ_12 : 12 * ((16 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6) ≤ β :=
    le_trans (le_max_right _ _) hβ_thr
  have hβ2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hβ_wc
  have hβ1 : (1 : ℝ) ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  let Mfine_half : Fin 4 → ℕ := fun α => 2 ^ k * M_half α
  have heven_fine : ∀ α : Fin 4, Lk α = 2 * Mfine_half α := by
    intro α; dsimp only [Lk, Mfine_half]; rw [hcas.1.1 α]; unfold dyadicLattice; rw [heven_M α]; ring
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hMfine_half2 : ∀ α : Fin 4, 2 ≤ Mfine_half α := by
    intro α; dsimp only [Mfine_half]; have := hMh2 α; nlinarith
  have hbLμ : 2 ^ k ≤ Lk μ := by
    rw [heven_fine μ]; dsimp only [Mfine_half]; have := hMh2 μ; nlinarith
  have hbLν : 2 ^ k ≤ Lk ν := by
    rw [heven_fine ν]; dsimp only [Mfine_half]; have := hMh2 ν; nlinarith
  rcases (coarseBlockPlaquette_stokes_and_peierls_concentration
    (N := N) (L := Lk) hμν (2 ^ k) x₀).2.2.2
    hN heven_fine hMfine_half2 hpow1 hbLμ hbLν hβ1 hlogLs with ⟨hst1, hst2, _⟩
  have hrate_pos : 0 < stage1CancelRate N := stage1CancelRate_pos hN
  have hexp_ge : stage1CancelRate N / 6 ≤ Real.exp (stage1CancelRate N / 6) :=
    le_trans (by linarith) (Real.add_one_le_exp (stage1CancelRate N / 6))
  have hpow16 : (((2 ^ k : ℕ) : ℝ) ^ 4) = (16 : ℝ) ^ k := by
    push_cast
    rw [← pow_mul, mul_comm k 4, pow_mul]
    norm_num
  have hpow256 : (((2 ^ k : ℕ) : ℝ) ^ 8) = (256 : ℝ) ^ k := by
    push_cast
    rw [← pow_mul, mul_comm k 8, pow_mul]
    norm_num
  have hβ_st : 2 * (((2 ^ k : ℕ) : ℝ) ^ 4) * stage1CancelRate N ≤ β := by
    calc 2 * (((2 ^ k : ℕ) : ℝ) ^ 4) * stage1CancelRate N
        = (12 * ((16 : ℝ) ^ k)) * (stage1CancelRate N / 6) := by rw [hpow16]; ring
      _ ≤ (12 * ((16 : ℝ) ^ k)) * Real.exp (stage1CancelRate N / 6) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = 12 * ((16 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6) := by ring
      _ ≤ β := hβ_12
  have hone : wilsonExpectation N Lk β (fun _ => (1 : ℝ)) = 1 := by
    unfold wilsonExpectation partitionFunction
    simp only [one_mul]; exact div_self (ne_of_gt (partitionFunction_pos N Lk β))
  have hpt : W = fun U => (1 : ℝ) +
      (-(1 / (2 * (N : ℝ)))) *
        frobNormSq ((coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U).1 - 1) := by
    funext U
    dsimp only [W]
    unfold planarRectWilsonLoopRe
    rw [← coarseBlockPlaquetteHolonomy_eq_planarRectLoopHolonomy_m47]
    have hd := plaquetteDefect_eq_frobNormSq_div hN1
      (coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U)
    field_simp [hNr_ne] at hd ⊢
    linarith
  have cfrob : Continuous (fun U : GaugeConfig N Lk =>
      frobNormSq ((coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U).1 - 1)) := by
    have hfn : (fun U : GaugeConfig N Lk =>
        frobNormSq ((coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U).1 - 1)) =
        fun U => (2 * (N : ℝ)) * (1 - W U) := by
      funext U
      dsimp only [W]
      unfold planarRectWilsonLoopRe
      rw [← coarseBlockPlaquetteHolonomy_eq_planarRectLoopHolonomy_m47]
      have hd := plaquetteDefect_eq_frobNormSq_div hN1
        (coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U)
      field_simp [hNr_ne] at hd ⊢
      linarith
    rw [hfn]
    exact continuous_const_mul_fn_m47 _
      (continuous_sub_fn_m47 continuous_const
        (continuous_planarRectWilsonLoopRe x₀ μ ν (2 ^ k) (2 ^ k)))
  have hmean_ge : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β W := by
    have hW_exp : wilsonExpectation N Lk β W =
        1 - (1 / (2 * (N : ℝ))) *
          wilsonExpectation N Lk β
            (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U).1 - 1)) := by
      conv_lhs => rw [hpt]
      rw [wilsonExpectation_add β continuous_const (continuous_const_mul_fn_m47 _ cfrob),
        hone, wilsonExpectation_const_mul]
      ring
    rw [hW_exp]
    have hdef_le :
        (1 / (2 * (N : ℝ))) *
          wilsonExpectation N Lk β
            (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U).1 - 1)) ≤
        1 / 2 := by
      calc (1 / (2 * (N : ℝ))) *
              wilsonExpectation N Lk β
                (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U).1 - 1))
          ≤ (1 / (2 * (N : ℝ))) *
              ((2 * (N : ℝ) * stage1CancelRate N * (((2 ^ k : ℕ) : ℝ) ^ 4)) / β) :=
            mul_le_mul_of_nonneg_left hst1 (by positivity)
        _ = ((((2 ^ k : ℕ) : ℝ) ^ 4) * stage1CancelRate N) / β := by
            field_simp [hNr_ne, hβ_ne]
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hβ_pos]; linarith
    linarith
  have hsq_le :
      wilsonExpectation N Lk β (fun U => (W U - 1) ^ 2) ≤
        (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
    have hpt_sq : (fun U : GaugeConfig N Lk => (W U - 1) ^ 2) =
        fun U => (1 / (4 * (N : ℝ) ^ 2)) *
          (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U).1 - 1)) ^ 2 := by
      funext U
      conv_lhs => rw [hpt]
      field_simp [hNr_ne]
      ring
    rw [hpt_sq, wilsonExpectation_const_mul]
    calc (1 / (4 * (N : ℝ) ^ 2)) *
            wilsonExpectation N Lk β
              (fun U =>
                (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν (2 ^ k) x₀ U).1 - 1)) ^ 2)
        ≤ (1 / (4 * (N : ℝ) ^ 2)) *
            ((8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * (((2 ^ k : ℕ) : ℝ) ^ 8)) /
              β ^ 2) :=
          mul_le_mul_of_nonneg_left hst2 (by positivity)
      _ = (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
          rw [hpow256]
          field_simp [hNr_ne, hβ_ne]
          ring
  exact ⟨hmean_ge, hsq_le⟩

/-- **Flagship Theorem 1 (Orientation-Reversal Symmetry, Four-Edge `HasSingleLinkCasimirEigen`,
Exact Dyson–Schwinger Casimir-Kernel Covariance, and Multi-Plane `2^k × 2^k` Rectangular
Alignment)**:
1. **Orientation-Reversal Holonomy & Trace Symmetry**:
   For every `x₀ : Site4D L`, `μ, ν : Fin 4`, `R, T : ℕ`, and `U : GaugeConfig N L`,
   `planarRectLoopHolonomy x₀ ν μ T R U = (planarRectLoopHolonomy x₀ μ ν R T U)⁻¹` and
   `planarRectWilsonLoopRe x₀ ν μ T R U = planarRectWilsonLoopRe x₀ μ ν R T U`.
2. **All-Four-Edge `HasSingleLinkCasimirEigen` (`-((N² - 1) / N)`)**:
   For every `1 ≤ N`, `x₀ : Site4D L`, `μ ≠ ν`, `1 ≤ R < L μ`, and `1 ≤ T < L ν`,
   `planarRectWilsonLoopRe x₀ μ ν R T` satisfies `HasSingleLinkCasimirEigen` with eigenvalue
   `-(((N : ℝ)² - 1) / (N : ℝ))` along every link of its bottom edge (`s < R`), right edge (`l < T`),
   top edge (`s < R`), and left edge (`l < T`).
3. **General `C²` Dyson–Schwinger Casimir-Kernel Covariance & Update-Independence Vanishing**:
   Whenever `1 ≤ N` and `∀ α, 2 ≤ L α`, every `HasSingleLinkCasimirEigen hN1 e₀ c F` satisfies
   `wilsonCovariance N L β F (dsCasimirKernel β e₀) = c * wilsonExpectation N L β F`, and every
   continuous `F` independent of `U e₀` (`∀ U V, F (Function.update U e₀ V) = F U`) satisfies
   `wilsonCovariance N L β F (dsCasimirKernel β e₀) = 0`.
4. **Constructive All-Plane `2^k × 2^k` Rectangular Alignment & Quadratic Concentration**:
   For `2 ≤ N`, `k : ℕ`, `M α = 2 * M_half α` (`2 ≤ M_half α`),
   `constructiveMultiscaleThreshold N k ≤ β`, `∀ i : Fin 3, Real.log β ≤ rgScaleLattice k M i.succ`,
   `μ < ν`, and `x₀ : Site4D (rgScaleLattice k M)`,
   `1 / 2 ≤ wilsonExpectation N (rgScaleLattice k M) β (planarRectWilsonLoopRe x₀ μ ν (2^k) (2^k))`
   and `wilsonExpectation N (rgScaleLattice k M) β (fun U => (W U - 1)²) ≤ (2 * 256^k * exp(stage1CancelRate N)) / β²`. -/
theorem planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance {N : ℕ} :
    (∀ {L : Fin 4 → ℕ} (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) (U : GaugeConfig N L),
      planarRectLoopHolonomy x₀ ν μ T R U = (planarRectLoopHolonomy x₀ μ ν R T U)⁻¹ ∧
      planarRectWilsonLoopRe x₀ ν μ T R U = planarRectWilsonLoopRe x₀ μ ν R T U) ∧
    (∀ (hN1 : 1 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
      (x₀ : Site4D L) {μ ν : Fin 4}, μ ≠ ν →
      ∀ {R T : ℕ}, 1 ≤ R → R < L μ → 1 ≤ T → T < L ν →
        (∀ {s : ℕ}, s < R →
          HasSingleLinkCasimirEigen hN1 (shiftSiteN x₀ μ s, μ)
            (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (planarRectWilsonLoopRe x₀ μ ν R T) ∧
          HasSingleLinkCasimirEigen hN1 (shiftSiteN (shiftSiteN x₀ ν T) μ s, μ)
            (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (planarRectWilsonLoopRe x₀ μ ν R T)) ∧
        (∀ {l : ℕ}, l < T →
          HasSingleLinkCasimirEigen hN1 (shiftSiteN (shiftSiteN x₀ μ R) ν l, ν)
            (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (planarRectWilsonLoopRe x₀ μ ν R T) ∧
          HasSingleLinkCasimirEigen hN1 (shiftSiteN x₀ ν l, ν)
            (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (planarRectWilsonLoopRe x₀ μ ν R T))) ∧
    (∀ (hN1 : 1 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)],
      (∀ α : Fin 4, 2 ≤ L α) →
      ∀ (β : ℝ) (e₀ : Link4D L),
        (∀ (c : ℝ) {F : GaugeConfig N L → ℝ},
          HasSingleLinkCasimirEigen hN1 e₀ c F →
            wilsonCovariance N L β F (dsCasimirKernel β e₀) =
              c * wilsonExpectation N L β F) ∧
        (∀ {F : GaugeConfig N L → ℝ}, Continuous F →
          (∀ (U : GaugeConfig N L) (V : SUN N), F (Function.update U e₀ V) = F U) →
            wilsonCovariance N L β F (dsCasimirKernel β e₀) = 0)) ∧
    (2 ≤ N → ∀ (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, M α = 2 * M_half α) →
      (∀ α : Fin 4, 2 ≤ M_half α) →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
      ∀ {μ ν : Fin 4}, μ < ν →
      ∀ (x₀ : Site4D (rgScaleLattice k M)),
        let Lk := rgScaleLattice k M
        let W := planarRectWilsonLoopRe (N := N) x₀ μ ν (2 ^ k) (2 ^ k)
        (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β W ∧
        wilsonExpectation N Lk β (fun U => (W U - 1) ^ 2) ≤
          (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2) :=
by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L x₀ μ ν R T U
    exact ⟨planarRectLoopHolonomy_swap_eq_inv_m47 x₀ μ ν R T U,
      planarRectWilsonLoopRe_swap_m47 x₀ μ ν R T U⟩
  · intro hN1 L _ x₀ μ ν hμν R T hR1 hRL hT1 hTL
    exact ⟨fun hs =>
        ⟨planarRectWilsonLoopRe_hasCasimirEigen_bottom_m47 hN1 x₀ hμν hRL hT1 hTL hs,
         planarRectWilsonLoopRe_hasCasimirEigen_top_m47 hN1 x₀ hμν hRL hT1 hTL hs⟩,
      fun hl =>
        ⟨planarRectWilsonLoopRe_hasCasimirEigen_right_m47 hN1 x₀ hμν hR1 hRL hTL hl,
         planarRectWilsonLoopRe_hasCasimirEigen_left_m47 hN1 x₀ hμν hR1 hRL hTL hl⟩⟩
  · intro hN1 L _ hL β e₀
    exact ⟨fun c {_F} heig => wilsonCovariance_dsCasimirKernel_of_casimirEigen_m47 hN1 hL β e₀ c heig,
      fun {_F} hFc hind => wilsonCovariance_dsCasimirKernel_of_update_indep_m47 hN1 hL β e₀ hFc hind⟩
  · intro hN k M M_half _ hev hMh2 β hβ hlog μ ν hμν x₀
    exact planarRect_2pow_alignment_and_sq_defect_m47 hN k hev hMh2 hβ hlog hμν x₀

/-! ## Section 2: `Ω_N(2^k / β²)` 4D-Volume-Uniform Coarse Zero-Momentum `0⁺⁺` Glueball
Susceptibility, `β²`-Cancelled Multiplicative Contraction, and Quarter-Torus `2^k`-Rung Collar
Coercivity -/

private abbrev CoarseSpatial3D_m47 (M : Fin 4 → ℕ) : Type :=
  ZMod (M 1) × ZMod (M 2) × ZMod (M 3)

private abbrev Backbone1Idx_m47 (k : ℕ) (M : Fin 4 → ℕ) : Type :=
  CoarseSpatial3D_m47 M × Fin (2 ^ k)

private def backbone1FineLink_m47 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (ys : Backbone1Idx_m47 k M) : Link4D (rgScaleLattice k M) :=
  (shiftSiteN (embedRGScaleSite k (embedZeroSliceSite ys.1)) 1 ys.2.1, 1)

private theorem embedEvenSite_val_m47 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (α : Fin 4) :
    (embedEvenSite z α).val = 2 * (z α).val := by
  have hz : (z α).val < M α := (z α).val_lt
  unfold embedEvenSite
  dsimp only
  exact ZMod.val_natCast_of_lt (by omega)

private theorem embedRGScaleSite_val_m47 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (α : Fin 4) :
    (embedRGScaleSite k z α).val = 2 ^ k * (z α).val := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, embedRGScaleSite]
      simp
  | succ k ih =>
      exact (embedEvenSite_val_m47 (embedRGScaleSite k z) α).trans
        (by rw [ih, pow_succ']; ring)

private theorem rgScaleLattice_eq_pow_mul_m47 (k : ℕ) (M : Fin 4 → ℕ) [∀ α, NeZero (M α)]
    (α : Fin 4) :
    rgScaleLattice k M α = 2 ^ k * M α := by
  rw [(multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := 1) k (M := M)).1.1 α]
  rfl

private theorem shiftSiteN_embedRGScaleSite_2pow_m47
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D M) (μ : Fin 4) :
    shiftSiteN (embedRGScaleSite k x) μ (2 ^ k) =
      embedRGScaleSite k (shiftSite x μ) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    rw [shiftSiteN_coord_self_m47]
    have hLμ : rgScaleLattice k M α = 2 ^ k * M α := rgScaleLattice_eq_pow_mul_m47 k M α
    have hx_lt : (x α).val < M α := (x α).val_lt
    have hbase :
        embedRGScaleSite k x α =
          ((2 ^ k * (x α).val : ℕ) : ZMod (rgScaleLattice k M α)) := by
      rw [← embedRGScaleSite_val_m47 k x α, ZMod.natCast_zmod_val]
    have hrhs :
        embedRGScaleSite k (shiftSite x α) α =
          ((2 ^ k * (shiftSite x α α).val : ℕ) : ZMod (rgScaleLattice k M α)) := by
      rw [← embedRGScaleSite_val_m47 k (shiftSite x α) α, ZMod.natCast_zmod_val]
    rw [hbase, hrhs, ← Nat.cast_add]
    have hsh : shiftSite x α α = x α + 1 := by simp [shiftSite]
    rw [hsh]
    by_cases hwrap : (x α).val + 1 < M α
    · have hv : (x α + 1).val = (x α).val + 1 := by
        have h1 : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (M α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt hwrap]
      rw [hv]
      have hmul : 2 ^ k * (x α).val + 2 ^ k = 2 ^ k * ((x α).val + 1) := by ring
      rw [hmul]
    · have hEqM : (x α).val + 1 = M α := by omega
      have hx1_zero : x α + 1 = 0 := by
        have h1 : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (M α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, hEqM, ZMod.natCast_self]
      rw [hx1_zero, ZMod.val_zero, mul_zero, Nat.cast_zero]
      have htot : 2 ^ k * (x α).val + 2 ^ k = rgScaleLattice k M α :=
        calc 2 ^ k * (x α).val + 2 ^ k
            = 2 ^ k * ((x α).val + 1) := by ring
          _ = 2 ^ k * M α := by rw [hEqM]
          _ = rgScaleLattice k M α := hLμ.symm
      rw [htot, ZMod.natCast_self]
  · rw [shiftSiteN_coord_other_m47 _ μ α hα]
    apply ZMod.val_injective
    rw [embedRGScaleSite_val_m47, embedRGScaleSite_val_m47]
    have hsh : shiftSite x μ α = x α := by simp [shiftSite, hα]
    rw [hsh]

private theorem shiftSite_embedZeroSliceSite_2_m47 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : CoarseSpatial3D_m47 M) :
    shiftSite (embedZeroSliceSite z) 2 =
      embedZeroSliceSite (z.1, z.2.1 + 1, z.2.2) := by
  ext α; fin_cases α <;> simp [shiftSite, embedZeroSliceSite]

private theorem shiftSite_embedZeroSliceSite_3_m47 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : CoarseSpatial3D_m47 M) :
    shiftSite (embedZeroSliceSite z) 3 =
      embedZeroSliceSite (z.1, z.2.1, z.2.2 + 1) := by
  ext α; fin_cases α <;> simp [shiftSite, embedZeroSliceSite]

private theorem backbone1FineLink_coords_m47 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (ys : Backbone1Idx_m47 k M) :
    (backbone1FineLink_m47 k ys).2 = 1 ∧
    (backbone1FineLink_m47 k ys).1 0 = 0 ∧
    ((backbone1FineLink_m47 k ys).1 0).val = 0 ∧
    ((backbone1FineLink_m47 k ys).1 1).val = 2 ^ k * ys.1.1.val + ys.2.1 ∧
    ((backbone1FineLink_m47 k ys).1 2).val = 2 ^ k * ys.1.2.1.val ∧
    ((backbone1FineLink_m47 k ys).1 3).val = 2 ^ k * ys.1.2.2.val := by
  have hz0 : embedZeroSliceSite ys.1 0 = 0 := rfl
  have hz1 : embedZeroSliceSite ys.1 1 = ys.1.1 := rfl
  have hz2 : embedZeroSliceSite ys.1 2 = ys.1.2.1 := rfl
  have hz3 : embedZeroSliceSite ys.1 3 = ys.1.2.2 := rfl
  have he0 : embedRGScaleSite k (embedZeroSliceSite ys.1) 0 = 0 := by
    apply ZMod.val_injective
    rw [embedRGScaleSite_val_m47, hz0, ZMod.val_zero, mul_zero, ZMod.val_zero]
  have hc0 : (backbone1FineLink_m47 k ys).1 0 = 0 := by
    dsimp only [backbone1FineLink_m47]
    rw [shiftSiteN_coord_other_m47 _ 1 0 (by decide), he0]
  have hc2 : ((backbone1FineLink_m47 k ys).1 2).val = 2 ^ k * ys.1.2.1.val := by
    dsimp only [backbone1FineLink_m47]
    rw [shiftSiteN_coord_other_m47 _ 1 2 (by decide), embedRGScaleSite_val_m47, hz2]
  have hc3 : ((backbone1FineLink_m47 k ys).1 3).val = 2 ^ k * ys.1.2.2.val := by
    dsimp only [backbone1FineLink_m47]
    rw [shiftSiteN_coord_other_m47 _ 1 3 (by decide), embedRGScaleSite_val_m47, hz3]
  have hc1 : ((backbone1FineLink_m47 k ys).1 1).val = 2 ^ k * ys.1.1.val + ys.2.1 := by
    dsimp only [backbone1FineLink_m47]
    rw [shiftSiteN_coord_self_m47]
    have hL1 : rgScaleLattice k M 1 = 2 ^ k * M 1 := rgScaleLattice_eq_pow_mul_m47 k M 1
    have hy1_lt : ys.1.1.val < M 1 := ys.1.1.val_lt
    have hs_lt : ys.2.1 < 2 ^ k := ys.2.2
    have hsum_lt : 2 ^ k * ys.1.1.val + ys.2.1 < rgScaleLattice k M 1 := by
      rw [hL1]; nlinarith
    have hbase_val :
        (embedRGScaleSite k (embedZeroSliceSite ys.1) 1).val = 2 ^ k * ys.1.1.val := by
      rw [embedRGScaleSite_val_m47, hz1]
    have hcast_base :
        embedRGScaleSite k (embedZeroSliceSite ys.1) 1 =
          ((2 ^ k * ys.1.1.val : ℕ) : ZMod (rgScaleLattice k M 1)) := by
      rw [← hbase_val, ZMod.natCast_zmod_val]
    rw [hcast_base, ← Nat.cast_add]
    exact ZMod.val_natCast_of_lt hsum_lt
  exact ⟨rfl, hc0, by rw [hc0, ZMod.val_zero], hc1, hc2, hc3⟩

private theorem backbone1FineLink_injective_m47 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (backbone1FineLink_m47 (M := M) k) := by
  intro ⟨⟨a₁, b₁, c₁⟩, s₁⟩ ⟨⟨a₂, b₂, c₂⟩, s₂⟩ heq
  have hp1 := backbone1FineLink_coords_m47 k ((a₁, b₁, c₁), s₁)
  have hp2 := backbone1FineLink_coords_m47 k ((a₂, b₂, c₂), s₂)
  have hpow_pos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  have hv1 : ((backbone1FineLink_m47 k ((a₁, b₁, c₁), s₁)).1 1).val =
      ((backbone1FineLink_m47 k ((a₂, b₂, c₂), s₂)).1 1).val := by rw [heq]
  have hv2 : ((backbone1FineLink_m47 k ((a₁, b₁, c₁), s₁)).1 2).val =
      ((backbone1FineLink_m47 k ((a₂, b₂, c₂), s₂)).1 2).val := by rw [heq]
  have hv3 : ((backbone1FineLink_m47 k ((a₁, b₁, c₁), s₁)).1 3).val =
      ((backbone1FineLink_m47 k ((a₂, b₂, c₂), s₂)).1 3).val := by rw [heq]
  rw [hp1.2.2.2.1, hp2.2.2.2.1] at hv1
  rw [hp1.2.2.2.2.1, hp2.2.2.2.2.1] at hv2
  rw [hp1.2.2.2.2.2, hp2.2.2.2.2.2] at hv3
  have hb : b₁ = b₂ := ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hpow_pos hv2)
  have hc : c₁ = c₂ := ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hpow_pos hv3)
  have hs1_lt : s₁.1 < 2 ^ k := s₁.2
  have hs2_lt : s₂.1 < 2 ^ k := s₂.2
  have ha_val : a₁.val = a₂.val := by nlinarith
  have hs_val : s₁.1 = s₂.1 := by nlinarith
  have ha : a₁ = a₂ := ZMod.val_injective _ ha_val
  have hs : s₁ = s₂ := Fin.ext hs_val
  subst ha; subst hb; subst hc; subst hs; rfl

private theorem zmod_even_add_one_ne_even_m47 {n : ℕ} [NeZero n]
    (h2n : 2 ≤ n) (hdvd : 2 ∣ n) {z₁ z₂ : ZMod n}
    (hz₁ : z₁.val % 2 = 0) (hz₂ : z₂.val % 2 = 0) :
    z₂ ≠ z₁ + 1 := by
  intro heq
  have hv : z₂.val = (z₁ + 1).val := congrArg ZMod.val heq
  rw [ZMod.val_add] at hv
  have hone : (1 : ZMod n).val = 1 := by
    rw [← Nat.cast_one]
    exact ZMod.val_natCast_of_lt (by omega)
  rw [hone] at hv
  have hmod : z₂.val % 2 = (z₁.val + 1) % 2 := by
    rw [hv, Nat.mod_mod_of_dvd _ hdvd]
  omega

private theorem backbone1FineLink_sharedIncidentPlaquettes_empty_m47
    {k : ℕ} (hk : 1 ≤ k) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {a b : Backbone1Idx_m47 k M} (hab : a ≠ b) :
    sharedIncidentPlaquettes (backbone1FineLink_m47 k a) (backbone1FineLink_m47 k b) = ∅ := by
  set e₁ := backbone1FineLink_m47 k a
  set e₂ := backbone1FineLink_m47 k b
  have hne : e₁ ≠ e₂ := fun h => hab (backbone1FineLink_injective_m47 k h)
  have hp1 := backbone1FineLink_coords_m47 k a
  have hp2 := backbone1FineLink_coords_m47 k b
  have h2_dvd_pow : 2 ∣ 2 ^ k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 k', pow_succ']
    exact dvd_mul_right 2 (2 ^ k')
  have hLk_ge2 : ∀ α : Fin 4, 2 ≤ rgScaleLattice k M α := by
    intro α
    rw [rgScaleLattice_eq_pow_mul_m47 k M α]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h2 : 2 ≤ M α := hM2 α
    nlinarith
  have hLk_even : ∀ α : Fin 4, 2 ∣ rgScaleLattice k M α := by
    intro α
    rw [rgScaleLattice_eq_pow_mul_m47 k M α]
    exact dvd_mul_of_dvd_left h2_dvd_pow (M α)
  have heven_coord : ∀ (ys : Backbone1Idx_m47 k M) (ν : Fin 4),
      ν ≠ 1 → ((backbone1FineLink_m47 k ys).1 ν).val % 2 = 0 := by
    intro ys ν hν1
    have hc := backbone1FineLink_coords_m47 k ys
    rcases h2_dvd_pow with ⟨m, hm⟩
    fin_cases ν <;> dsimp only
    · change ((backbone1FineLink_m47 k ys).1 0).val % 2 = 0
      rw [hc.2.2.1]
    · exact absurd rfl hν1
    · change ((backbone1FineLink_m47 k ys).1 2).val % 2 = 0
      obtain ⟨n, hn⟩ : ∃ n : ℕ, ((backbone1FineLink_m47 k ys).1 2).val = 2 ^ k * n :=
        ⟨ys.1.2.1.val, hc.2.2.2.2.1⟩
      rw [hn, hm, mul_assoc]
      exact Nat.mul_mod_right 2 (m * n)
    · change ((backbone1FineLink_m47 k ys).1 3).val % 2 = 0
      obtain ⟨n, hn⟩ : ∃ n : ℕ, ((backbone1FineLink_m47 k ys).1 3).val = 2 ^ k * n :=
        ⟨ys.1.2.2.val, hc.2.2.2.2.2⟩
      rw [hn, hm, mul_assoc]
      exact Nat.mul_mod_right 2 (m * n)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  unfold sharedIncidentPlaquettes incidentPlaquettes at hp
  rw [Finset.mem_filter, Finset.mem_filter] at hp
  have hm1 : e₁ ∈ boundaryFinset p := hp.1.2
  have hm2 : e₂ ∈ boundaryFinset p := hp.2
  rcases p with ⟨⟨w, σ, τ⟩, hστ⟩
  have hdir1 : ∀ {e : Link4D (rgScaleLattice k M)},
      e ∈ boundaryFinset ⟨(w, (σ, τ)), hστ⟩ → e.2 = 1 →
        (σ = 1 ∧ (e.1 = w ∨ e.1 = shiftSite w τ)) ∨
        (τ = 1 ∧ σ = 0 ∧ (e.1 = w ∨ e.1 = shiftSite w 0)) := by
    intro e he hed
    rcases Finset.mem_image.mp he with ⟨idx, _, hidx⟩
    fin_cases idx
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have hs : σ = 1 := by rw [← hidx] at hed; exact hed
      exact Or.inl ⟨hs, Or.inl (congrArg Prod.fst hidx).symm⟩
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have ht : τ = 1 := by rw [← hidx] at hed; exact hed
      have hs0 : σ = 0 := by
        have hlt : σ.1 < 1 := by simpa [ht] using hστ
        exact Fin.ext (by omega)
      exact Or.inr ⟨ht, hs0, Or.inr (by rw [← hs0]; exact (congrArg Prod.fst hidx).symm)⟩
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have hs : σ = 1 := by rw [← hidx] at hed; exact hed
      exact Or.inl ⟨hs, Or.inr (congrArg Prod.fst hidx).symm⟩
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have ht : τ = 1 := by rw [← hidx] at hed; exact hed
      have hs0 : σ = 0 := by
        have hlt : σ.1 < 1 := by simpa [ht] using hστ
        exact Fin.ext (by omega)
      exact Or.inr ⟨ht, hs0, Or.inl (congrArg Prod.fst hidx).symm⟩
  have hc1 := hdir1 hm1 hp1.1
  have hc2 := hdir1 hm2 hp2.1
  have he12_site_ne : e₁.1 ≠ e₂.1 := fun hs =>
    hne (Prod.ext hs (hp1.1.trans hp2.1.symm))
  have hstep_contra : ∀ (ν : Fin 4), ν ≠ 1 →
      (e₁.1 = w ∨ e₁.1 = shiftSite w ν) →
      (e₂.1 = w ∨ e₂.1 = shiftSite w ν) → False := by
    intro ν hν1 h1v h2v
    rcases h1v with h1w | h1s <;> rcases h2v with h2w | h2s
    · exact he12_site_ne (h1w.trans h2w.symm)
    · have hadd : e₂.1 ν = e₁.1 ν + 1 := by
        rw [h2s, h1w]; simp [shiftSite]
      exact zmod_even_add_one_ne_even_m47 (hLk_ge2 ν) (hLk_even ν)
        (heven_coord a ν hν1) (heven_coord b ν hν1) hadd
    · have hadd : e₁.1 ν = e₂.1 ν + 1 := by
        rw [h1s, h2w]; simp [shiftSite]
      exact zmod_even_add_one_ne_even_m47 (hLk_ge2 ν) (hLk_even ν)
        (heven_coord b ν hν1) (heven_coord a ν hν1) hadd
    · exact he12_site_ne (h1s.trans h2s.symm)
  rcases hc1 with ⟨hσ1, h1v⟩ | ⟨hτ1, _, h1v⟩
  · rcases hc2 with ⟨_, h2v⟩ | ⟨hτ1, _, _⟩
    · have hτ_ne1 : τ ≠ 1 := by rw [← hσ1]; exact ne_of_gt hστ
      exact hstep_contra τ hτ_ne1 h1v h2v
    · omega
  · rcases hc2 with ⟨hσ1, _⟩ | ⟨_, _, h2v⟩
    · omega
    · exact hstep_contra 0 (by decide) h1v h2v

private def unshiftSpatial3D_m47 {L : Fin 4 → ℕ} (i : Fin 3) (b : Bool) :
    (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) ≃ (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) :=
  if b then
    match i with
    | ⟨0, _⟩ =>
      { toFun := fun y => (y.1 - 1, y.2.1, y.2.2)
        invFun := fun y => (y.1 + 1, y.2.1, y.2.2)
        left_inv := fun y => by ext <;> simp
        right_inv := fun y => by ext <;> simp }
    | ⟨1, _⟩ =>
      { toFun := fun y => (y.1, y.2.1 - 1, y.2.2)
        invFun := fun y => (y.1, y.2.1 + 1, y.2.2)
        left_inv := fun y => by ext <;> simp
        right_inv := fun y => by ext <;> simp }
    | ⟨2, _⟩ =>
      { toFun := fun y => (y.1, y.2.1, y.2.2 - 1)
        invFun := fun y => (y.1, y.2.1, y.2.2 + 1)
        left_inv := fun y => by ext <;> simp
        right_inv := fun y => by ext <;> simp }
  else Equiv.refl _

private theorem unshiftSiteIf_embedZeroSliceSite_m47 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (i : Fin 3) (b : Bool) (y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) :
    unshiftSiteIf (embedZeroSliceSite y) i.succ b =
      embedZeroSliceSite (unshiftSpatial3D_m47 i b y) := by
  fin_cases i <;> cases b <;> ext α <;> fin_cases α <;>
    simp [unshiftSiteIf, embedZeroSliceSite, unshiftSpatial3D_m47]

private theorem update_zero_embedZeroSliceSite_m47 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) :
    Function.update (embedZeroSliceSite y) 0 0 = embedZeroSliceSite y := by
  ext α; fin_cases α <;> simp [embedZeroSliceSite]

private theorem sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : GaugeConfig N L) :
    sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) U =
      (1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) *
        ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          zeroSliceCubicScalarPlaquette (embedZeroSliceSite y) U := by
  unfold sliceZeroMomentumOctahedralClover
  apply congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
  have hshift0 : ∀ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
      sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite y) U =
        zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y) U := by
    intro y
    unfold sliceOctahedralScalarPlaquette
    rw [timeShiftConfig_zero]
  simp_rw [hshift0]
  unfold zeroSliceOctahedralScalarPlaquette zeroSliceCubicScalarPlaquette
  rw [← Finset.sum_div, ← Finset.sum_div]
  have hsum_clover :
      (∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
        ∑ c : CloverIdx,
          (plaquetteHolonomy U (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re) =
      4 * ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
        ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (plaquetteHolonomy U
            (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite y) q)).1.trace.re := by
    rw [Finset.sum_comm]
    have hper_c : ∀ c : CloverIdx,
        (∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          (plaquetteHolonomy U (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re) =
        ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          (plaquetteHolonomy U
            (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite y) c.1)).1.trace.re := by
      intro ⟨q, b₁, b₂⟩
      let eqY : (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) ≃
          (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) :=
        (unshiftSpatial3D_m47 q.1.1 b₁).trans (unshiftSpatial3D_m47 q.1.2 b₂)
      refine Fintype.sum_equiv eqY _ _ fun y => ?_
      have hpl : zeroSliceCloverPlaquette (embedZeroSliceSite y) (q, b₁, b₂) =
          zeroSliceSpatialPlanePlaquette (embedZeroSliceSite (eqY y)) q := by
        unfold zeroSliceCloverPlaquette zeroSliceSpatialPlanePlaquette
        dsimp only [eqY, Equiv.trans_apply]
        rw [update_zero_embedZeroSliceSite_m47 y,
          unshiftSiteIf_embedZeroSliceSite_m47 q.1.1 b₁ y,
          unshiftSiteIf_embedZeroSliceSite_m47 q.1.2 b₂,
          update_zero_embedZeroSliceSite_m47]
      rw [hpl]
    simp_rw [hper_c]
    rw [Fintype.sum_prod_type]
    have hcard_b : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    have hinner : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        (∑ _b : Bool × Bool,
          ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
            (plaquetteHolonomy U
              (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite y) q)).1.trace.re) =
        4 * ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          (plaquetteHolonomy U
            (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite y) q)).1.trace.re := by
      intro q
      rw [Finset.sum_const, hcard_b, nsmul_eq_mul, Nat.cast_ofNat]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum_clover]
  ring

private theorem sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    IsZeroSliceSpatialObservable (sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0))) ∧
      (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
        sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) (gaugeTransform g U) =
          sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) U) ∧
      Continuous (sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U₁ U₂ heq
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47 U₁,
      sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47 U₂]
    apply congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
    refine Finset.sum_congr rfl fun y _ => ?_
    exact isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (embedZeroSliceSite y)
      U₁ U₂ heq
  · intro g U
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47,
      sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47]
    apply congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
    refine Finset.sum_congr rfl fun y _ => ?_
    exact zeroSliceCubicScalarPlaquette_gaugeTransform (embedZeroSliceSite y) g U
  · have hfn : sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0)) =
        fun U => (1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) *
          ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
            zeroSliceCubicScalarPlaquette (embedZeroSliceSite y) U :=
      funext sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47
    rw [hfn]
    exact continuous_const.mul (continuous_finsetSum _ fun y _ =>
      continuous_zeroSliceCubicScalarPlaquette (embedZeroSliceSite y))

private theorem zeroSliceCubic_pureRGDecimate_eq_three_planes_m47
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : CoarseSpatial3D_m47 M) (U : GaugeConfig N (rgScaleLattice k M)) :
    zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) (pureRGDecimate k U) =
      (1 / 3 : ℝ) *
        (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 2 (2 ^ k) (2 ^ k) U +
          planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 3 (2 ^ k) (2 ^ k) U +
          planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 2 3 (2 ^ k) (2 ^ k) U) := by
  have hm45 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
    (N := N) (M := M)).1 k
  unfold zeroSliceCubicScalarPlaquette
  have hsum3 :
      ∀ g : { q : Fin 3 × Fin 3 // q.1 < q.2 } → ℝ,
        (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, g q) =
          g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ + g ⟨(1, 2), by decide⟩ := by
    intro g
    have huniv : (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  rw [hsum3]
  have hp : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
      (plaquetteHolonomy (pureRGDecimate k U)
          (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z) q)).1.trace.re / (N : ℝ) =
        planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z))
          q.1.1.succ q.1.2.succ (2 ^ k) (2 ^ k) U := by
    intro q
    have hr := hm45.2.2.1 (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z) q) U
    have hsite : (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z) q).1.1 =
        embedZeroSliceSite z := by
      unfold zeroSliceSpatialPlanePlaquette
      dsimp only
      exact update_zero_embedZeroSliceSite_m47 z
    have hd1 : (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z) q).1.2.1 = q.1.1.succ := rfl
    have hd2 : (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z) q).1.2.2 = q.1.2.succ := rfl
    rw [hsite, hd1, hd2] at hr
    exact hr
  have hdiv :
      ∀ a b c : ℝ,
        (a + b + c) / (3 * (N : ℝ)) =
          (1 / 3 : ℝ) * (a / (N : ℝ) + b / (N : ℝ) + c / (N : ℝ)) := by
    intro a b c; ring
  rw [hdiv, hp ⟨(0, 1), by decide⟩, hp ⟨(0, 2), by decide⟩, hp ⟨(1, 2), by decide⟩]
  rfl

private theorem coarseZeroMomentum_dsCasimirKernel_cov_formula_m47
    {N : ℕ} (hN1 : 1 ≤ N) (k : ℕ)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (β : ℝ) (y : CoarseSpatial3D_m47 M) (s : Fin (2 ^ k)) :
    let Lk := rgScaleLattice k M
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
    let e₀ := backbone1FineLink_m47 k (y, s)
    let y_sub2 : CoarseSpatial3D_m47 M := (y.1, y.2.1 - 1, y.2.2)
    let y_sub3 : CoarseSpatial3D_m47 M := (y.1, y.2.1, y.2.2 - 1)
    let W12 : CoarseSpatial3D_m47 M → GaugeConfig N Lk → ℝ := fun z =>
      planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 2 (2 ^ k) (2 ^ k)
    let W13 : CoarseSpatial3D_m47 M → GaugeConfig N Lk → ℝ := fun z =>
      planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 3 (2 ^ k) (2 ^ k)
    wilsonCovariance N Lk β F_zm (dsCasimirKernel β e₀) =
      -(1 / (3 * Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ))) *
        (((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
        (wilsonExpectation N Lk β (W12 y) +
          wilsonExpectation N Lk β (W12 y_sub2) +
          wilsonExpectation N Lk β (W13 y) +
          wilsonExpectation N Lk β (W13 y_sub3)) := by
  classical
  intro Lk O_zm F_zm e₀ y_sub2 y_sub3 W12 W13
  let W23 : CoarseSpatial3D_m47 M → GaugeConfig N Lk → ℝ := fun z =>
    planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 2 3 (2 ^ k) (2 ^ k)
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
    intro α
    dsimp only [Lk]
    rw [rgScaleLattice_eq_pow_mul_m47 k M α]
    have := hM2 α
    nlinarith
  have h2k_lt : ∀ α : Fin 4, 2 ^ k < Lk α := by
    intro α
    dsimp only [Lk]
    rw [rgScaleLattice_eq_pow_mul_m47 k M α]
    have := hM2 α
    nlinarith
  have hK_cont : Continuous (dsCasimirKernel (N := N) (L := Lk) β e₀) :=
    continuous_dsCasimirKernel β e₀
  have hFzm_decomp :
      F_zm = fun U =>
        (1 / (3 * Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ))) *
          ((∑ z : CoarseSpatial3D_m47 M, W12 z U) +
            (∑ z : CoarseSpatial3D_m47 M, W13 z U) +
            (∑ z : CoarseSpatial3D_m47 M, W23 z U)) := by
    funext U
    dsimp only [F_zm, O_zm, Function.comp_apply]
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47 (pureRGDecimate k U)]
    have hpt :
        (∑ z : CoarseSpatial3D_m47 M,
          zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) (pureRGDecimate k U)) =
        (1 / 3 : ℝ) *
          ((∑ z : CoarseSpatial3D_m47 M, W12 z U) +
            (∑ z : CoarseSpatial3D_m47 M, W13 z U) +
            (∑ z : CoarseSpatial3D_m47 M, W23 z U)) := by
      simp_rw [zeroSliceCubic_pureRGDecimate_eq_three_planes_m47 k _ U]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hpt]
    ring
  have hcov23 : ∀ z : CoarseSpatial3D_m47 M,
      wilsonCovariance N Lk β (W23 z) (dsCasimirKernel β e₀) = 0 := by
    intro z
    refine wilsonCovariance_dsCasimirKernel_of_update_indep_m47 hN1 hLk2 β e₀
      (continuous_planarRectWilsonLoopRe _ 2 3 (2 ^ k) (2 ^ k)) fun U V => ?_
    dsimp only [W23]
    unfold planarRectWilsonLoopRe planarRectLoopHolonomy
    have hdir2 : ∀ (x : Site4D Lk) (j : ℕ), j < 2 ^ k → (shiftSiteN x 2 j, (2 : Fin 4)) ≠ e₀ :=
      fun _ _ _ h => (by decide : (2 : Fin 4) ≠ 1) (congrArg Prod.snd h)
    have hdir3 : ∀ (x : Site4D Lk) (j : ℕ), j < 2 ^ k → (shiftSiteN x 3 j, (3 : Fin 4)) ≠ e₀ :=
      fun _ _ _ h => (by decide : (3 : Fin 4) ≠ 1) (congrArg Prod.snd h)
    rw [lineHolonomy_update_of_ne_m47 _ 2 (2 ^ k) e₀ V U (hdir2 _),
      lineHolonomy_update_of_ne_m47 _ 3 (2 ^ k) e₀ V U (hdir3 _),
      lineHolonomy_update_of_ne_m47 _ 2 (2 ^ k) e₀ V U (hdir2 _),
      lineHolonomy_update_of_ne_m47 _ 3 (2 ^ k) e₀ V U (hdir3 _)]
  have hy_ne_sub2 : y ≠ y_sub2 := by
    intro heq
    have h2 : y.2.1 = y.2.1 - 1 := congrArg (fun z : CoarseSpatial3D_m47 M => z.2.1) heq
    have h10 : ((1 : ℕ) : ZMod (M 2)) = 0 := by
      have := congrArg (fun w => y.2.1 - w) h2
      simpa using this.symm
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_natCast_of_lt (by have := hM2 2; omega), ZMod.val_zero] at hv
    omega
  have hcov12_y :
      wilsonCovariance N Lk β (W12 y) (dsCasimirKernel β e₀) =
        -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) * wilsonExpectation N Lk β (W12 y) := by
    have heig : HasSingleLinkCasimirEigen hN1 e₀ (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (W12 y) :=
      planarRectWilsonLoopRe_hasCasimirEigen_bottom_m47 hN1
        (embedRGScaleSite k (embedZeroSliceSite y)) (by decide)
        (h2k_lt 1) hpow1 (h2k_lt 2) s.2
    exact wilsonCovariance_dsCasimirKernel_of_casimirEigen_m47 hN1 hLk2 β e₀ _ heig
  have hcov12_sub2 :
      wilsonCovariance N Lk β (W12 y_sub2) (dsCasimirKernel β e₀) =
        -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) * wilsonExpectation N Lk β (W12 y_sub2) := by
    have htop_site :
        shiftSiteN (embedRGScaleSite k (embedZeroSliceSite y_sub2)) 2 (2 ^ k) =
          embedRGScaleSite k (embedZeroSliceSite y) := by
      rw [shiftSiteN_embedRGScaleSite_2pow_m47, shiftSite_embedZeroSliceSite_2_m47]
      dsimp only [y_sub2]
      have hcancel : (y.1, y.2.1 - 1 + 1, y.2.2) = y := by
        rcases y with ⟨a, b, c⟩; ext <;> simp
      rw [hcancel]
    have heig := planarRectWilsonLoopRe_hasCasimirEigen_top_m47 (N := N) hN1
      (embedRGScaleSite k (embedZeroSliceSite y_sub2)) (μ := 1) (ν := 2) (by decide)
      (h2k_lt 1) hpow1 (h2k_lt 2) s.2
    rw [htop_site] at heig
    have heig' : HasSingleLinkCasimirEigen hN1 e₀ (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (W12 y_sub2) :=
      heig
    exact wilsonCovariance_dsCasimirKernel_of_casimirEigen_m47 hN1 hLk2 β e₀ _ heig'
  have hcov12_other : ∀ z : CoarseSpatial3D_m47 M, z ≠ y → z ≠ y_sub2 →
      wilsonCovariance N Lk β (W12 z) (dsCasimirKernel β e₀) = 0 := by
    intro z hzy hz_sub2
    refine wilsonCovariance_dsCasimirKernel_of_update_indep_m47 hN1 hLk2 β e₀
      (continuous_planarRectWilsonLoopRe _ 1 2 (2 ^ k) (2 ^ k)) fun U V => ?_
    dsimp only [W12]
    unfold planarRectWilsonLoopRe planarRectLoopHolonomy
    have hbot : ∀ j : ℕ, j < 2 ^ k →
        (shiftSiteN (embedRGScaleSite k (embedZeroSliceSite z)) 1 j, (1 : Fin 4)) ≠ e₀ := by
      intro j hj heq
      have heq' : backbone1FineLink_m47 k (z, ⟨j, hj⟩) = backbone1FineLink_m47 k (y, s) := heq
      have hinj := backbone1FineLink_injective_m47 k heq'
      exact hzy (congrArg Prod.fst hinj)
    have htop : ∀ j : ℕ, j < 2 ^ k →
        (shiftSiteN
          (shiftSiteN (embedRGScaleSite k (embedZeroSliceSite z)) 2 (2 ^ k)) 1 j,
            (1 : Fin 4)) ≠ e₀ := by
      intro j hj heq
      rw [shiftSiteN_embedRGScaleSite_2pow_m47, shiftSite_embedZeroSliceSite_2_m47] at heq
      have heq' :
          backbone1FineLink_m47 k ((z.1, z.2.1 + 1, z.2.2), ⟨j, hj⟩) =
            backbone1FineLink_m47 k (y, s) := heq
      have hinj := backbone1FineLink_injective_m47 k heq'
      have hz_eq : (z.1, z.2.1 + 1, z.2.2) = y := congrArg Prod.fst hinj
      apply hz_sub2
      dsimp only [y_sub2]
      rw [← hz_eq]
      rcases z with ⟨a, b, c⟩; ext <;> simp
    have hdir2 : ∀ (x : Site4D Lk) (j : ℕ), j < 2 ^ k → (shiftSiteN x 2 j, (2 : Fin 4)) ≠ e₀ :=
      fun _ _ _ h => (by decide : (2 : Fin 4) ≠ 1) (congrArg Prod.snd h)
    rw [lineHolonomy_update_of_ne_m47 _ 1 (2 ^ k) e₀ V U hbot,
      lineHolonomy_update_of_ne_m47 _ 2 (2 ^ k) e₀ V U (hdir2 _),
      lineHolonomy_update_of_ne_m47 _ 1 (2 ^ k) e₀ V U htop,
      lineHolonomy_update_of_ne_m47 _ 2 (2 ^ k) e₀ V U (hdir2 _)]
  have hy_ne_sub3 : y ≠ y_sub3 := by
    intro heq
    have h3 : y.2.2 = y.2.2 - 1 := congrArg (fun z : CoarseSpatial3D_m47 M => z.2.2) heq
    have h10 : ((1 : ℕ) : ZMod (M 3)) = 0 := by
      have := congrArg (fun w => y.2.2 - w) h3
      simpa using this.symm
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_natCast_of_lt (by have := hM2 3; omega), ZMod.val_zero] at hv
    omega
  have hcov13_y :
      wilsonCovariance N Lk β (W13 y) (dsCasimirKernel β e₀) =
        -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) * wilsonExpectation N Lk β (W13 y) := by
    have heig : HasSingleLinkCasimirEigen hN1 e₀ (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (W13 y) :=
      planarRectWilsonLoopRe_hasCasimirEigen_bottom_m47 hN1
        (embedRGScaleSite k (embedZeroSliceSite y)) (by decide)
        (h2k_lt 1) hpow1 (h2k_lt 3) s.2
    exact wilsonCovariance_dsCasimirKernel_of_casimirEigen_m47 hN1 hLk2 β e₀ _ heig
  have hcov13_sub3 :
      wilsonCovariance N Lk β (W13 y_sub3) (dsCasimirKernel β e₀) =
        -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) * wilsonExpectation N Lk β (W13 y_sub3) := by
    have htop_site :
        shiftSiteN (embedRGScaleSite k (embedZeroSliceSite y_sub3)) 3 (2 ^ k) =
          embedRGScaleSite k (embedZeroSliceSite y) := by
      rw [shiftSiteN_embedRGScaleSite_2pow_m47, shiftSite_embedZeroSliceSite_3_m47]
      dsimp only [y_sub3]
      have hcancel : (y.1, y.2.1, y.2.2 - 1 + 1) = y := by
        rcases y with ⟨a, b, c⟩; ext <;> simp
      rw [hcancel]
    have heig := planarRectWilsonLoopRe_hasCasimirEigen_top_m47 (N := N) hN1
      (embedRGScaleSite k (embedZeroSliceSite y_sub3)) (μ := 1) (ν := 3) (by decide)
      (h2k_lt 1) hpow1 (h2k_lt 3) s.2
    rw [htop_site] at heig
    have heig' : HasSingleLinkCasimirEigen hN1 e₀ (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (W13 y_sub3) :=
      heig
    exact wilsonCovariance_dsCasimirKernel_of_casimirEigen_m47 hN1 hLk2 β e₀ _ heig'
  have hcov13_other : ∀ z : CoarseSpatial3D_m47 M, z ≠ y → z ≠ y_sub3 →
      wilsonCovariance N Lk β (W13 z) (dsCasimirKernel β e₀) = 0 := by
    intro z hzy hz_sub3
    refine wilsonCovariance_dsCasimirKernel_of_update_indep_m47 hN1 hLk2 β e₀
      (continuous_planarRectWilsonLoopRe _ 1 3 (2 ^ k) (2 ^ k)) fun U V => ?_
    dsimp only [W13]
    unfold planarRectWilsonLoopRe planarRectLoopHolonomy
    have hbot : ∀ j : ℕ, j < 2 ^ k →
        (shiftSiteN (embedRGScaleSite k (embedZeroSliceSite z)) 1 j, (1 : Fin 4)) ≠ e₀ := by
      intro j hj heq
      have heq' : backbone1FineLink_m47 k (z, ⟨j, hj⟩) = backbone1FineLink_m47 k (y, s) := heq
      have hinj := backbone1FineLink_injective_m47 k heq'
      exact hzy (congrArg Prod.fst hinj)
    have htop : ∀ j : ℕ, j < 2 ^ k →
        (shiftSiteN
          (shiftSiteN (embedRGScaleSite k (embedZeroSliceSite z)) 3 (2 ^ k)) 1 j,
            (1 : Fin 4)) ≠ e₀ := by
      intro j hj heq
      rw [shiftSiteN_embedRGScaleSite_2pow_m47, shiftSite_embedZeroSliceSite_3_m47] at heq
      have heq' :
          backbone1FineLink_m47 k ((z.1, z.2.1, z.2.2 + 1), ⟨j, hj⟩) =
            backbone1FineLink_m47 k (y, s) := heq
      have hinj := backbone1FineLink_injective_m47 k heq'
      have hz_eq : (z.1, z.2.1, z.2.2 + 1) = y := congrArg Prod.fst hinj
      apply hz_sub3
      dsimp only [y_sub3]
      rw [← hz_eq]
      rcases z with ⟨a, b, c⟩; ext <;> simp
    have hdir3 : ∀ (x : Site4D Lk) (j : ℕ), j < 2 ^ k → (shiftSiteN x 3 j, (3 : Fin 4)) ≠ e₀ :=
      fun _ _ _ h => (by decide : (3 : Fin 4) ≠ 1) (congrArg Prod.snd h)
    rw [lineHolonomy_update_of_ne_m47 _ 1 (2 ^ k) e₀ V U hbot,
      lineHolonomy_update_of_ne_m47 _ 3 (2 ^ k) e₀ V U (hdir3 _),
      lineHolonomy_update_of_ne_m47 _ 1 (2 ^ k) e₀ V U htop,
      lineHolonomy_update_of_ne_m47 _ 3 (2 ^ k) e₀ V U (hdir3 _)]
  have hsum_two : ∀ (g : CoarseSpatial3D_m47 M → ℝ) (u v : CoarseSpatial3D_m47 M),
      u ≠ v → (∀ z, z ≠ u → z ≠ v → g z = 0) →
      (∑ z : CoarseSpatial3D_m47 M, g z) = g u + g v := by
    intro g u v huv hzero
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) g
        (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : ∑ z ∈ (Finset.univ.erase u).erase v, g z = 0 :=
      Finset.sum_eq_zero fun z hz =>
        hzero z (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))
          (Finset.ne_of_mem_erase hz)
    rw [hrest, add_zero]
  have hc12 : Continuous (fun U : GaugeConfig N Lk => ∑ z : CoarseSpatial3D_m47 M, W12 z U) :=
    continuous_finsetSum _ fun z _ => continuous_planarRectWilsonLoopRe _ 1 2 (2 ^ k) (2 ^ k)
  have hc13 : Continuous (fun U : GaugeConfig N Lk => ∑ z : CoarseSpatial3D_m47 M, W13 z U) :=
    continuous_finsetSum _ fun z _ => continuous_planarRectWilsonLoopRe _ 1 3 (2 ^ k) (2 ^ k)
  have hc23 : Continuous (fun U : GaugeConfig N Lk => ∑ z : CoarseSpatial3D_m47 M, W23 z U) :=
    continuous_finsetSum _ fun z _ => continuous_planarRectWilsonLoopRe _ 2 3 (2 ^ k) (2 ^ k)
  rw [hFzm_decomp,
    wilsonCovariance_const_mul_left_m47 β _ _ _,
    wilsonCovariance_add_left_m47 β (continuous_add_fn_m47 hc12 hc13) hc23 hK_cont,
    wilsonCovariance_add_left_m47 β hc12 hc13 hK_cont,
    wilsonCovariance_finset_sum_left_m47 β Finset.univ W12
      (fun _ _ => continuous_planarRectWilsonLoopRe _ 1 2 (2 ^ k) (2 ^ k)) hK_cont,
    wilsonCovariance_finset_sum_left_m47 β Finset.univ W13
      (fun _ _ => continuous_planarRectWilsonLoopRe _ 1 3 (2 ^ k) (2 ^ k)) hK_cont,
    wilsonCovariance_finset_sum_left_m47 β Finset.univ W23
      (fun _ _ => continuous_planarRectWilsonLoopRe _ 2 3 (2 ^ k) (2 ^ k)) hK_cont,
    hsum_two _ y y_sub2 hy_ne_sub2 hcov12_other,
    hsum_two _ y y_sub3 hy_ne_sub3 hcov13_other,
    Finset.sum_eq_zero (fun z _ => hcov23 z),
    hcov12_y, hcov12_sub2, hcov13_y, hcov13_sub3]
  ring

private theorem wilsonVariance_le_expect_sub_const_sq_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {G : GaugeConfig N L → ℝ} (hG : Continuous G) (c : ℝ) :
    wilsonVariance N L β G ≤ wilsonExpectation N L β (fun U => (G U - c) ^ 2) := by
  let μ := wilsonExpectation N L β G
  have hone : wilsonExpectation N L β (fun _ => (1 : ℝ)) = 1 := by
    unfold wilsonExpectation partitionFunction
    simp only [one_mul]; exact div_self (ne_of_gt (partitionFunction_pos N L β))
  have hconst : ∀ a : ℝ, wilsonExpectation N L β (fun _ : GaugeConfig N L => a) = a := by
    intro a
    have ha : (fun _ : GaugeConfig N L => a) = fun _ => a * (1 : ℝ) := by funext _; ring
    rw [ha, wilsonExpectation_const_mul β a (fun _ => (1 : ℝ)), hone, mul_one]
  let f₁ : GaugeConfig N L → ℝ := fun U => (G U - μ) ^ 2
  let f₂ : GaugeConfig N L → ℝ := fun U => (2 * (μ - c)) * (G U - μ)
  let f₃ : GaugeConfig N L → ℝ := fun _ => (μ - c) ^ 2
  have hpt : (fun U : GaugeConfig N L => (G U - c) ^ 2) =
      fun U => (f₁ U + f₂ U) + f₃ U := by
    funext U; dsimp only [f₁, f₂, f₃]; ring
  have c_dev : Continuous (fun U : GaugeConfig N L => G U - μ) := hG.sub continuous_const
  have c_sq : Continuous f₁ := (continuous_pow 2).comp c_dev
  have c_lin : Continuous f₂ := continuous_const_mul_fn_m47 (2 * (μ - c)) c_dev
  rw [hpt,
    wilsonExpectation_add β (continuous_add_fn_m47 c_sq c_lin) continuous_const,
    wilsonExpectation_add β c_sq c_lin,
    wilsonExpectation_const_mul β (2 * (μ - c)) (fun U => G U - μ),
    wilsonExpectation_sub_m47 β hG continuous_const,
    hconst μ, hconst ((μ - c) ^ 2)]
  unfold wilsonVariance
  dsimp only [f₁, μ]
  nlinarith [sq_nonneg (μ - c)]


private theorem sq_finset_sum_le_card_mul_sum_sq_m47
    {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hinner : ∀ i : ι,
      (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
    intro i
    have hpt : ∀ j : ι, (f i - f j) ^ 2 = ((f i) ^ 2 - 2 * f i * f j) + (f j) ^ 2 :=
      fun j => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [hinner] at hnn
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hnn
  have hmid : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ x : ι, 2 * f x * (∑ j ∈ s, f j) = (2 * ∑ j ∈ s, f j) * f x :=
      fun x => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    ring
  rw [hmid] at hnn
  linarith

private abbrev Backbone0EvenIdx_m47 (M M_half : Fin 4 → ℕ) : Type :=
  ZMod (M 1) × Fin (M_half 2) × Fin (M_half 3)

private def backbone0EvenSite3D_m47 {M M_half : Fin 4 → ℕ}
    (ys : Backbone0EvenIdx_m47 M M_half) : CoarseSpatial3D_m47 M :=
  (ys.1, ((2 * ys.2.1.1 : ℕ) : ZMod (M 2)), ((2 * ys.2.2.1 : ℕ) : ZMod (M 3)))

private def backbone0EvenFineLink_m47 {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (ys : Backbone0EvenIdx_m47 M M_half) : Link4D (rgScaleLattice 0 M) :=
  backbone1FineLink_m47 0 (backbone0EvenSite3D_m47 ys, ⟨0, by decide⟩)

private theorem backbone0EvenSite3D_coords_m47 {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (ys : Backbone0EvenIdx_m47 M M_half) :
    (backbone0EvenSite3D_m47 ys).2.1.val = 2 * ys.2.1.1 ∧
    (backbone0EvenSite3D_m47 ys).2.2.val = 2 * ys.2.2.1 := by
  have h2 : 2 * ys.2.1.1 < M 2 := by
    have := heven_M 2; have := ys.2.1.2; omega
  have h3 : 2 * ys.2.2.1 < M 3 := by
    have := heven_M 3; have := ys.2.2.2; omega
  exact ⟨ZMod.val_natCast_of_lt h2, ZMod.val_natCast_of_lt h3⟩

private theorem backbone0EvenFineLink_injective_m47 {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α) :
    Function.Injective (backbone0EvenFineLink_m47 (M := M) (M_half := M_half)) := by
  intro a b heq
  have hinj := backbone1FineLink_injective_m47 0 heq
  have hs : backbone0EvenSite3D_m47 a = backbone0EvenSite3D_m47 b := congrArg Prod.fst hinj
  have ha1 : a.1 = b.1 := congrArg (fun z : CoarseSpatial3D_m47 M => z.1) hs
  have hv2 : (backbone0EvenSite3D_m47 a).2.1.val = (backbone0EvenSite3D_m47 b).2.1.val :=
    congrArg (fun z : CoarseSpatial3D_m47 M => z.2.1.val) hs
  have hv3 : (backbone0EvenSite3D_m47 a).2.2.val = (backbone0EvenSite3D_m47 b).2.2.val :=
    congrArg (fun z : CoarseSpatial3D_m47 M => z.2.2.val) hs
  rw [(backbone0EvenSite3D_coords_m47 heven_M a).1,
    (backbone0EvenSite3D_coords_m47 heven_M b).1] at hv2
  rw [(backbone0EvenSite3D_coords_m47 heven_M a).2,
    (backbone0EvenSite3D_coords_m47 heven_M b).2] at hv3
  have ha2 : a.2.1 = b.2.1 := Fin.ext (by omega)
  have ha3 : a.2.2 = b.2.2 := Fin.ext (by omega)
  rcases a with ⟨x₁, u₂, u₃⟩; rcases b with ⟨y₁, v₂, v₃⟩
  dsimp only at ha1 ha2 ha3
  subst ha1; subst ha2; subst ha3; rfl

private theorem backbone0EvenFineLink_sharedIncidentPlaquettes_empty_m47
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {a b : Backbone0EvenIdx_m47 M M_half} (hab : a ≠ b) :
    sharedIncidentPlaquettes
      (backbone0EvenFineLink_m47 a) (backbone0EvenFineLink_m47 b) = ∅ := by
  set e₁ := backbone0EvenFineLink_m47 a
  set e₂ := backbone0EvenFineLink_m47 b
  have hne : e₁ ≠ e₂ := fun h => hab (backbone0EvenFineLink_injective_m47 heven_M h)
  have hp1 := backbone1FineLink_coords_m47 0 (backbone0EvenSite3D_m47 a, ⟨0, by decide⟩)
  have hp2 := backbone1FineLink_coords_m47 0 (backbone0EvenSite3D_m47 b, ⟨0, by decide⟩)
  have hL0_ge2 : ∀ α : Fin 4, 2 ≤ rgScaleLattice 0 M α := by
    intro α
    rw [rgScaleLattice_eq_pow_mul_m47 0 M α, pow_zero, one_mul, heven_M α]
    have := hMh2 α; omega
  have hL0_even : ∀ α : Fin 4, 2 ∣ rgScaleLattice 0 M α := by
    intro α
    rw [rgScaleLattice_eq_pow_mul_m47 0 M α, pow_zero, one_mul, heven_M α]
    exact dvd_mul_right 2 (M_half α)
  have heven_coord : ∀ (ys : Backbone0EvenIdx_m47 M M_half) (ν : Fin 4),
      ν ≠ 1 → ((backbone0EvenFineLink_m47 ys).1 ν).val % 2 = 0 := by
    intro ys ν hν1
    have hc := backbone1FineLink_coords_m47 0 (backbone0EvenSite3D_m47 ys, ⟨0, by decide⟩)
    have h23 := backbone0EvenSite3D_coords_m47 heven_M ys
    have hc0 : ((backbone0EvenFineLink_m47 ys).1 0).val = 0 := hc.2.2.1
    have hc2 : ((backbone0EvenFineLink_m47 ys).1 2).val = 2 * ys.2.1.1 := by
      obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ,
          ((backbone0EvenFineLink_m47 ys).1 2).val = 2 ^ (0 : ℕ) * n ∧ n = 2 * ys.2.1.1 :=
        ⟨(backbone0EvenSite3D_m47 ys).2.1.val, hc.2.2.2.2.1, h23.1⟩
      rw [hn1, hn2]; ring
    have hc3 : ((backbone0EvenFineLink_m47 ys).1 3).val = 2 * ys.2.2.1 := by
      obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ,
          ((backbone0EvenFineLink_m47 ys).1 3).val = 2 ^ (0 : ℕ) * n ∧ n = 2 * ys.2.2.1 :=
        ⟨(backbone0EvenSite3D_m47 ys).2.2.val, hc.2.2.2.2.2, h23.2⟩
      rw [hn1, hn2]; ring
    fin_cases ν <;> dsimp only
    · change ((backbone0EvenFineLink_m47 ys).1 0).val % 2 = 0
      rw [hc0]
    · exact absurd rfl hν1
    · change ((backbone0EvenFineLink_m47 ys).1 2).val % 2 = 0
      rw [hc2]; omega
    · change ((backbone0EvenFineLink_m47 ys).1 3).val % 2 = 0
      rw [hc3]; omega
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  unfold sharedIncidentPlaquettes incidentPlaquettes at hp
  rw [Finset.mem_filter, Finset.mem_filter] at hp
  have hm1 : e₁ ∈ boundaryFinset p := hp.1.2
  have hm2 : e₂ ∈ boundaryFinset p := hp.2
  rcases p with ⟨⟨w, σ, τ⟩, hστ⟩
  have hdir1 : ∀ {e : Link4D (rgScaleLattice 0 M)},
      e ∈ boundaryFinset ⟨(w, (σ, τ)), hστ⟩ → e.2 = 1 →
        (σ = 1 ∧ (e.1 = w ∨ e.1 = shiftSite w τ)) ∨
        (τ = 1 ∧ σ = 0 ∧ (e.1 = w ∨ e.1 = shiftSite w 0)) := by
    intro e he hed
    rcases Finset.mem_image.mp he with ⟨idx, _, hidx⟩
    fin_cases idx
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have hs : σ = 1 := by rw [← hidx] at hed; exact hed
      exact Or.inl ⟨hs, Or.inl (congrArg Prod.fst hidx).symm⟩
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have ht : τ = 1 := by rw [← hidx] at hed; exact hed
      have hs0 : σ = 0 := by
        have hlt : σ.1 < 1 := by simpa [ht] using hστ
        exact Fin.ext (by omega)
      exact Or.inr ⟨ht, hs0, Or.inr (by rw [← hs0]; exact (congrArg Prod.fst hidx).symm)⟩
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have hs : σ = 1 := by rw [← hidx] at hed; exact hed
      exact Or.inl ⟨hs, Or.inr (congrArg Prod.fst hidx).symm⟩
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have ht : τ = 1 := by rw [← hidx] at hed; exact hed
      have hs0 : σ = 0 := by
        have hlt : σ.1 < 1 := by simpa [ht] using hστ
        exact Fin.ext (by omega)
      exact Or.inr ⟨ht, hs0, Or.inl (congrArg Prod.fst hidx).symm⟩
  have hc1 := hdir1 hm1 hp1.1
  have hc2 := hdir1 hm2 hp2.1
  have he12_site_ne : e₁.1 ≠ e₂.1 := fun hs =>
    hne (Prod.ext hs (hp1.1.trans hp2.1.symm))
  have hstep_contra : ∀ (ν : Fin 4), ν ≠ 1 →
      (e₁.1 = w ∨ e₁.1 = shiftSite w ν) →
      (e₂.1 = w ∨ e₂.1 = shiftSite w ν) → False := by
    intro ν hν1 h1v h2v
    rcases h1v with h1w | h1s <;> rcases h2v with h2w | h2s
    · exact he12_site_ne (h1w.trans h2w.symm)
    · have hadd : e₂.1 ν = e₁.1 ν + 1 := by rw [h2s, h1w]; simp [shiftSite]
      exact zmod_even_add_one_ne_even_m47 (hL0_ge2 ν) (hL0_even ν)
        (heven_coord a ν hν1) (heven_coord b ν hν1) hadd
    · have hadd : e₁.1 ν = e₂.1 ν + 1 := by rw [h1s, h2w]; simp [shiftSite]
      exact zmod_even_add_one_ne_even_m47 (hL0_ge2 ν) (hL0_even ν)
        (heven_coord b ν hν1) (heven_coord a ν hν1) hadd
    · exact he12_site_ne (h1s.trans h2s.symm)
  rcases hc1 with ⟨hσ1, h1v⟩ | ⟨hτ1, _, h1v⟩
  · rcases hc2 with ⟨_, h2v⟩ | ⟨hτ1, _, _⟩
    · have hτ_ne1 : τ ≠ 1 := by rw [← hσ1]; exact ne_of_gt hστ
      exact hstep_contra τ hτ_ne1 h1v h2v
    · omega
  · rcases hc2 with ⟨hσ1, _⟩ | ⟨_, _, h2v⟩
    · omega
    · exact hstep_contra 0 (by decide) h1v h2v

private theorem singleBackbone1_cov_sq_div_ge_m47
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (ys : Backbone1Idx_m47 k M) :
    let Lk := rgScaleLattice k M
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
    let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
    (1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      (wilsonCovariance N Lk β F_zm (dsCasimirKernel β (backbone1FineLink_m47 k ys))) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
  intro Lk O_zm F_zm V3_c
  have hN1 : 1 ≤ N := by omega
  have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven_M α; have := hMh2 α; omega
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  have hV3_pos : 0 < V3_c := by
    dsimp only [V3_c]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by have := hM2 1; omega)
      (by have := hM2 2; omega)) (by have := hM2 3; omega))
  have hV3_ne : V3_c ≠ 0 := ne_of_gt hV3_pos
  have hsqrt_ne : Real.sqrt V3_c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hV3_pos)
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2m1_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hN2m1_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hN2m1_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  rcases ys with ⟨y, s⟩
  have hcov := coarseZeroMomentum_dsCasimirKernel_cov_formula_m47 (N := N) hN1 k hM2 β y s
  dsimp only at hcov
  let y_sub2 : CoarseSpatial3D_m47 M := (y.1, y.2.1 - 1, y.2.2)
  let y_sub3 : CoarseSpatial3D_m47 M := (y.1, y.2.1, y.2.2 - 1)
  let S4 : ℝ :=
    wilsonExpectation N Lk β
      (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite y)) 1 2 (2 ^ k) (2 ^ k)) +
    wilsonExpectation N Lk β
      (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite y_sub2)) 1 2 (2 ^ k) (2 ^ k)) +
    wilsonExpectation N Lk β
      (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite y)) 1 3 (2 ^ k) (2 ^ k)) +
    wilsonExpectation N Lk β
      (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite y_sub3)) 1 3 (2 ^ k) (2 ^ k))
  have h1 : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β
      (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite y)) 1 2 (2 ^ k) (2 ^ k)) :=
    (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
      (by decide : (1 : Fin 4) < 2) _).1
  have h2 : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β
      (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite y_sub2)) 1 2 (2 ^ k) (2 ^ k)) :=
    (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
      (by decide : (1 : Fin 4) < 2) _).1
  have h3 : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β
      (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite y)) 1 3 (2 ^ k) (2 ^ k)) :=
    (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
      (by decide : (1 : Fin 4) < 3) _).1
  have h4 : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β
      (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite y_sub3)) 1 3 (2 ^ k) (2 ^ k)) :=
    (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
      (by decide : (1 : Fin 4) < 3) _).1
  have hS4_ge2 : (2 : ℝ) ≤ S4 := by dsimp only [S4]; linarith
  have hS4_sq : (4 : ℝ) ≤ S4 ^ 2 := by nlinarith
  change _ ≤ (wilsonCovariance N Lk β F_zm (dsCasimirKernel β (backbone1FineLink_m47 k (y, s)))) ^ 2 / _
  rw [hcov]
  change (1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) ≤
    (-(1 / (3 * Real.sqrt V3_c)) * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * S4) ^ 2 /
      (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)
  have halg :
      (-(1 / (3 * Real.sqrt V3_c)) * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * S4) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) =
        (S4 ^ 2 / 4) * ((1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2))) := by
    have hsq_root : (Real.sqrt V3_c) ^ 2 = V3_c := Real.sq_sqrt (le_of_lt hV3_pos)
    have hnum :
        (-(1 / (3 * Real.sqrt V3_c)) * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * S4) ^ 2 =
          (S4 ^ 2 * ((N : ℝ) ^ 2 - 1) ^ 2) / (9 * (Real.sqrt V3_c) ^ 2 * (N : ℝ) ^ 2) := by
      field_simp [hsqrt_ne, hNr_ne]
      ring
    rw [hnum, hsq_root]
    field_simp [hV3_ne, hNr_ne, hN2m1_ne, hβ_ne]
    ring
  rw [halg]
  have hbase_nn : 0 ≤ (1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) := by
    positivity
  have h1le : (1 : ℝ) ≤ S4 ^ 2 / 4 := by linarith
  calc (1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2))
      = 1 * ((1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2))) := (one_mul _).symm
    _ ≤ (S4 ^ 2 / 4) * ((1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2))) :=
        mul_le_mul_of_nonneg_right h1le hbase_nn

private theorem list_length_mul_le_sum_map_m47
    {α : Type*} (l : List α) (g : α → ℝ) (c : ℝ)
    (hle : ∀ x ∈ l, c ≤ g x) :
    (l.length : ℝ) * c ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      have ha : c ≤ g a := hle a List.mem_cons_self
      have hr : (rest.length : ℝ) * c ≤ (rest.map g).sum :=
        ih fun x hx => hle x (List.mem_cons_of_mem a hx)
      nlinarith

private def prodList_m47 {α β : Type*} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap fun a => l₂.map fun b => (a, b)

private theorem length_prodList_m47 {α β : Type*} (l₁ : List α) (l₂ : List β) :
    (prodList_m47 l₁ l₂).length = l₁.length * l₂.length := by
  unfold prodList_m47
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
      ring

private theorem mem_prodList_iff_m47 {α β : Type*} {l₁ : List α} {l₂ : List β} {p : α × β} :
    p ∈ prodList_m47 l₁ l₂ ↔ p.1 ∈ l₁ ∧ p.2 ∈ l₂ := by
  rcases p with ⟨a, b⟩
  unfold prodList_m47
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a', ha', b', hb', heq⟩
    cases heq
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

private theorem nodup_prodList_m47 {α β : Type*} {l₁ : List α} {l₂ : List β}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) :
    (prodList_m47 l₁ l₂).Nodup := by
  unfold prodList_m47
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
      rw [List.nodup_cons] at h1
      rcases h1 with ⟨ha_not, hrest_nd⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨h2.map (fun b₁ b₂ h => congrArg Prod.snd h), ih hrest_nd, ?_⟩
      intro x hx1 y hy2 hxy
      subst hxy
      rcases List.mem_map.mp hx1 with ⟨b, _, rfl⟩
      have hm := (mem_prodList_iff_m47 (l₁ := rest) (l₂ := l₂) (p := (a, b))).mp hy2
      exact ha_not hm.1

private def finToBackbone1Idx_m47 (k : ℕ) (M : Fin 4 → ℕ)
    (u : Fin (M 1) × Fin (M 2) × Fin (M 3) × Fin (2 ^ k)) : Backbone1Idx_m47 k M :=
  ((((u.1.1 : ℕ) : ZMod (M 1)),
    ((u.2.1.1 : ℕ) : ZMod (M 2)),
    ((u.2.2.1.1 : ℕ) : ZMod (M 3))), u.2.2.2)

private theorem finToBackbone1Idx_injective_m47 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (finToBackbone1Idx_m47 k M) := by
  intro ⟨u₁, u₂, u₃, s₁⟩ ⟨v₁, v₂, v₃, s₂⟩ heq
  have hs : s₁ = s₂ := congrArg Prod.snd heq
  have hc := congrArg Prod.fst heq
  have h1 : (((u₁.1 : ℕ) : ZMod (M 1))).val = (((v₁.1 : ℕ) : ZMod (M 1))).val :=
    congrArg (fun z : CoarseSpatial3D_m47 M => z.1.val) hc
  have h2 : (((u₂.1 : ℕ) : ZMod (M 2))).val = (((v₂.1 : ℕ) : ZMod (M 2))).val :=
    congrArg (fun z : CoarseSpatial3D_m47 M => z.2.1.val) hc
  have h3 : (((u₃.1 : ℕ) : ZMod (M 3))).val = (((v₃.1 : ℕ) : ZMod (M 3))).val :=
    congrArg (fun z : CoarseSpatial3D_m47 M => z.2.2.val) hc
  rw [ZMod.val_natCast_of_lt u₁.2, ZMod.val_natCast_of_lt v₁.2] at h1
  rw [ZMod.val_natCast_of_lt u₂.2, ZMod.val_natCast_of_lt v₂.2] at h2
  rw [ZMod.val_natCast_of_lt u₃.2, ZMod.val_natCast_of_lt v₃.2] at h3
  cases Fin.ext h1; cases Fin.ext h2; cases Fin.ext h3; cases hs; rfl

private def finToBackbone0EvenIdx_m47 (M M_half : Fin 4 → ℕ)
    (u : Fin (M 1) × Fin (M_half 2) × Fin (M_half 3)) : Backbone0EvenIdx_m47 M M_half :=
  (((u.1.1 : ℕ) : ZMod (M 1)), u.2.1, u.2.2)

private theorem finToBackbone0EvenIdx_injective_m47
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (finToBackbone0EvenIdx_m47 M M_half) := by
  intro ⟨u₁, u₂, u₃⟩ ⟨v₁, v₂, v₃⟩ heq
  have h1 : (((u₁.1 : ℕ) : ZMod (M 1))).val = (((v₁.1 : ℕ) : ZMod (M 1))).val :=
    congrArg (fun z : Backbone0EvenIdx_m47 M M_half => z.1.val) heq
  rw [ZMod.val_natCast_of_lt u₁.2, ZMod.val_natCast_of_lt v₁.2] at h1
  have h2 : u₂ = v₂ := congrArg (fun z : Backbone0EvenIdx_m47 M M_half => z.2.1) heq
  have h3 : u₃ = v₃ := congrArg (fun z : Backbone0EvenIdx_m47 M M_half => z.2.2) heq
  cases Fin.ext h1; cases h2; cases h3; rfl

private theorem coarseZeroMomentum_fluct_ge_pos_m47
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk1 : 1 ≤ k)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) :
    let Lk := rgScaleLattice k M
    let Mfine := 2 ^ k * M_half 0
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
    ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) := by
  intro Lk Mfine O_zm F_zm
  have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven_M α; have := hMh2 α; omega
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hMfine2 : 2 ≤ Mfine := by dsimp only [Mfine]; have := hMh2 0; nlinarith
  have heven_Lk0 : Lk 0 = 2 * Mfine := by
    dsimp only [Lk, Mfine]; rw [rgScaleLattice_eq_pow_mul_m47 k M 0, heven_M 0]; ring
  have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m47 k M α]; have := hM2 α; nlinarith
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
    ⟨hO_zs, _, hO_cont⟩
  have hF_zs : IsZeroSliceSpatialObservable F_zm :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 hO_zs
  have hF_cont : Continuous F_zm :=
    hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.1
  have hF_past : ∀ U₁ U₂ : GaugeConfig N Lk,
      (∀ e : Link4D Lk, IsPastFoldedLink Mfine 0 e → U₁ e = U₂ e) → F_zm U₁ = F_zm U₂ := by
    intro U₁ U₂ heq
    refine hF_zs U₁ U₂ fun e he2 he0 => heq e ?_
    unfold IsPastFoldedLink; simp [he2, he0]
  let raw := prodList_m47 (List.finRange (M 1))
    (prodList_m47 (List.finRange (M 2))
      (prodList_m47 (List.finRange (M 3)) (List.finRange (2 ^ k))))
  let linkFn := backbone1FineLink_m47 k ∘ finToBackbone1Idx_m47 k M
  have hlinkFn_inj : Function.Injective linkFn :=
    (backbone1FineLink_injective_m47 k).comp (finToBackbone1Idx_injective_m47 k)
  have hraw_nd : raw.Nodup :=
    nodup_prodList_m47 (List.nodup_finRange _)
      (nodup_prodList_m47 (List.nodup_finRange _)
        (nodup_prodList_m47 (List.nodup_finRange _) (List.nodup_finRange _)))
  let es : List (Link4D Lk) := raw.map linkFn
  have hnd : es.Nodup := hraw_nd.map hlinkFn_inj
  have hdisj : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → sharedIncidentPlaquettes e₁ e₂ = ∅ := by
    intro e₁ h1 e₂ h2 hne
    rcases List.mem_map.mp h1 with ⟨u₁, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨u₂, _, rfl⟩
    exact backbone1FineLink_sharedIncidentPlaquettes_empty_m47 hk1 hM2 fun h =>
      hne (congrArg (backbone1FineLink_m47 k) h)
  have hes_past : ∀ e ∈ es, IsPastFoldedLink Mfine (0 + 1 - 1) e := by
    intro e he
    rcases List.mem_map.mp he with ⟨u, _, rfl⟩
    have hc := backbone1FineLink_coords_m47 k (finToBackbone1Idx_m47 k M u)
    dsimp only [linkFn, Function.comp_apply]
    unfold IsPastFoldedLink; simp [hc.1, hc.2.2.1]
  have hT1_eq : blockFoldedTransfer Mfine 0 β 1 F_zm = foldedTransfer Mfine 0 β F_zm := rfl
  have hsum_le_fluct :
      (es.map (fun e =>
        (wilsonCovariance N Lk β F_zm (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2))).sum ≤
        wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) :=
    (pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div hN hLk2 hβ_pos es hdisj hnd
      hF_cont).trans
      (by
        have hpb := pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct
          (k := 0) (ℓ := 1) heven_Lk0 (le_refl 1)
          (by omega : 0 + 1 ≤ Mfine) es hes_past β hF_cont hF_past
        rwa [hT1_eq] at hpb)
  let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
  have hV3_pos : 0 < V3_c := Nat.cast_pos.mpr (Nat.mul_pos
    (Nat.mul_pos (by have := hM2 1; omega) (by have := hM2 2; omega)) (by have := hM2 3; omega))
  have hV3_ne : V3_c ≠ 0 := ne_of_gt hV3_pos
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hper : ∀ e ∈ es,
      (1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        (wilsonCovariance N Lk β F_zm (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
    intro e he
    rcases List.mem_map.mp he with ⟨u, _, rfl⟩
    exact singleBackbone1_cov_sq_div_ge_m47 hN k heven_M hMh2 hβ_thr hlogLs
      (finToBackbone1Idx_m47 k M u)
  have hlist_lb := list_length_mul_le_sum_map_m47 es _ _ hper
  have hlen_nat : es.length = M 1 * (M 2 * (M 3 * 2 ^ k)) := by
    dsimp only [es, raw]
    rw [List.length_map, length_prodList_m47, length_prodList_m47, length_prodList_m47,
      List.length_finRange, List.length_finRange, List.length_finRange, List.length_finRange]
  have hlen : (es.length : ℝ) = V3_c * ((2 : ℝ) ^ k) := by
    rw [hlen_nat]; dsimp only [V3_c]; push_cast; ring
  have hprod_eq :
      (es.length : ℝ) * ((1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2))) =
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) := by
    rw [hlen]; field_simp [hV3_ne, hNr_ne, hβ_ne]
  rw [hprod_eq] at hlist_lb
  exact hlist_lb.trans hsum_le_fluct

private theorem coarseZeroMomentum_fluct_ge_zero_m47
    {N : ℕ} (hN : 2 ≤ N)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N 0 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice 0 M i.succ : ℕ) : ℝ)) :
    let L0 := rgScaleLattice 0 M
    let Mfine := 2 ^ 0 * M_half 0
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let F_zm : GaugeConfig N L0 → ℝ := O_zm ∘ pureRGDecimate 0
    ((2 : ℝ) ^ (0 : ℕ)) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      wilsonExpectation N L0 β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) := by
  intro L0 Mfine O_zm F_zm
  have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven_M α; have := hMh2 α; omega
  have hMfine2 : 2 ≤ Mfine := by dsimp only [Mfine]; have := hMh2 0; omega
  have heven_L0 : L0 0 = 2 * Mfine := by
    dsimp only [L0, Mfine]; rw [rgScaleLattice_eq_pow_mul_m47 0 M 0, heven_M 0]; ring
  have hL0_2 : ∀ α : Fin 4, 2 ≤ L0 α := by
    intro α; dsimp only [L0]; rw [rgScaleLattice_eq_pow_mul_m47 0 M α]; have := hM2 α; omega
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
    ⟨hO_zs, _, hO_cont⟩
  have hF_zs : IsZeroSliceSpatialObservable F_zm :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 0).1 hO_zs
  have hF_cont : Continuous F_zm :=
    hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) 0 (M := M)).1.2.1
  have hF_past : ∀ U₁ U₂ : GaugeConfig N L0,
      (∀ e : Link4D L0, IsPastFoldedLink Mfine 0 e → U₁ e = U₂ e) → F_zm U₁ = F_zm U₂ := by
    intro U₁ U₂ heq
    refine hF_zs U₁ U₂ fun e he2 he0 => heq e ?_
    unfold IsPastFoldedLink; simp [he2, he0]
  let raw0 := prodList_m47 (List.finRange (M 1))
    (prodList_m47 (List.finRange (M_half 2)) (List.finRange (M_half 3)))
  let linkFn0 := backbone0EvenFineLink_m47 (M := M) (M_half := M_half) ∘
    finToBackbone0EvenIdx_m47 M M_half
  have hlinkFn0_inj : Function.Injective linkFn0 :=
    (backbone0EvenFineLink_injective_m47 heven_M).comp finToBackbone0EvenIdx_injective_m47
  have hraw0_nd : raw0.Nodup :=
    nodup_prodList_m47 (List.nodup_finRange _)
      (nodup_prodList_m47 (List.nodup_finRange _) (List.nodup_finRange _))
  let es0 : List (Link4D L0) := raw0.map linkFn0
  have hnd0 : es0.Nodup := hraw0_nd.map hlinkFn0_inj
  have hdisj0 : ∀ e₁ ∈ es0, ∀ e₂ ∈ es0, e₁ ≠ e₂ → sharedIncidentPlaquettes e₁ e₂ = ∅ := by
    intro e₁ h1 e₂ h2 hne
    rcases List.mem_map.mp h1 with ⟨u₁, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨u₂, _, rfl⟩
    exact backbone0EvenFineLink_sharedIncidentPlaquettes_empty_m47 heven_M hMh2 fun h =>
      hne (congrArg backbone0EvenFineLink_m47 h)
  have hes0_past : ∀ e ∈ es0, IsPastFoldedLink Mfine (0 + 1 - 1) e := by
    intro e he
    rcases List.mem_map.mp he with ⟨u, _, rfl⟩
    have hc := backbone1FineLink_coords_m47 0
      (backbone0EvenSite3D_m47 (finToBackbone0EvenIdx_m47 M M_half u), ⟨0, by decide⟩)
    have hd : (linkFn0 u).2 = 1 := hc.1
    have hv : ((linkFn0 u).1 0).val = 0 := hc.2.2.1
    unfold IsPastFoldedLink; simp [hd, hv]
  have hT1_eq : blockFoldedTransfer Mfine 0 β 1 F_zm = foldedTransfer Mfine 0 β F_zm := rfl
  have hsum0_le :
      (es0.map (fun e =>
        (wilsonCovariance N L0 β F_zm (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2))).sum ≤
        wilsonExpectation N L0 β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) :=
    (pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div hN hL0_2 hβ_pos es0 hdisj0 hnd0
      hF_cont).trans
      (by
        have hpb := pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct
          (k := 0) (ℓ := 1) heven_L0 (le_refl 1)
          (by omega : 0 + 1 ≤ Mfine) es0 hes0_past β hF_cont hF_past
        rwa [hT1_eq] at hpb)
  let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hper0 : ∀ e ∈ es0,
      (1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        (wilsonCovariance N L0 β F_zm (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
    intro e he
    rcases List.mem_map.mp he with ⟨u, _, rfl⟩
    exact singleBackbone1_cov_sq_div_ge_m47 hN 0 heven_M hMh2 hβ_thr hlogLs
      (backbone0EvenSite3D_m47 (finToBackbone0EvenIdx_m47 M M_half u), ⟨0, by decide⟩)
  have hlist0_lb := list_length_mul_le_sum_map_m47 es0 _ _ hper0
  have hlen0_nat : es0.length = M 1 * (M_half 2 * M_half 3) := by
    dsimp only [es0, raw0]
    rw [List.length_map, length_prodList_m47, length_prodList_m47,
      List.length_finRange, List.length_finRange, List.length_finRange]
  have hlen0_pos : 0 < es0.length := by
    rw [hlen0_nat]
    exact Nat.mul_pos (by have := hM2 1; omega)
      (Nat.mul_pos (by have := hMh2 2; omega) (by have := hMh2 3; omega))
  have hes0_ne : (es0.length : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hlen0_pos)
  have hlen0 : 4 * (es0.length : ℝ) = V3_c := by
    rw [hlen0_nat]; dsimp only [V3_c]; rw [heven_M 2, heven_M 3]; push_cast; ring
  have hprod0_eq :
      (es0.length : ℝ) * ((1 / V3_c) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2))) =
        ((2 : ℝ) ^ (0 : ℕ)) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) := by
    rw [← hlen0]
    simp only [pow_zero, one_mul]
    field_simp [hes0_ne, hNr_ne, hβ_ne]
    ring
  rw [hprod0_eq] at hlist0_lb
  exact hlist0_lb.trans hsum0_le

private theorem coarseZeroMomentum_fluct_and_drop_ge_m47
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) :
    let Lk := rgScaleLattice k M
    let Mfine := 2 ^ k * M_half 0
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
    ((1 ≤ k →
      ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) ∧
      (∀ {t : ℕ}, 1 ≤ t → t ≤ 2 * Mfine - 1 →
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          sliceConnectedCorrelator N Lk β F_zm 0 - sliceConnectedCorrelator N Lk β F_zm t) ∧
      (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm τ)) ∧
    (((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) ∧
    (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
      ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm τ))) := by
  intro Lk Mfine wk O_zm F_zm
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hMfine2 : 2 ≤ Mfine := by dsimp only [Mfine]; have := hMh2 0; nlinarith
  have heven_Lk0 : Lk 0 = 2 * Mfine := by
    dsimp only [Lk, Mfine]; rw [rgScaleLattice_eq_pow_mul_m47 k M 0, heven_M 0]; ring
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  have hβ0 : 0 ≤ β := le_of_lt hβ_pos
  rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
    ⟨hO_zs, hO_gauge, hO_cont⟩
  have hF_zs : IsZeroSliceSpatialObservable F_zm :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 hO_zs
  have hcorr_pull : ∀ τ : ℕ,
      weightedConnectedCorrelator wk O_zm τ =
        sliceConnectedCorrelator N Lk β F_zm (2 ^ k * τ) :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k (heven_M 0) (hMh2 0) hβ0 hO_zs hO_gauge hO_cont).1.2.2
  have hF_cont : Continuous F_zm :=
    hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.1
  have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F_zm (gaugeTransform Γ U) = F_zm U := by
    intro Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F_zm, O_zm, Function.comp_apply]
    rw [hγ, hO_gauge γ_c]
  have hF_past : ∀ U₁ U₂ : GaugeConfig N Lk,
      (∀ e : Link4D Lk, IsPastFoldedLink Mfine 0 e → U₁ e = U₂ e) → F_zm U₁ = F_zm U₂ := by
    intro U₁ U₂ heq
    refine hF_zs U₁ U₂ fun e he2 he0 => heq e ?_
    unfold IsPastFoldedLink; simp [he2, he0]
  have hpyth := wilsonVariance_foldedTransfer_pythagoras heven_Lk0 (by omega : 0 < Mfine)
    β hF_cont hF_past
  have hratio := (wilsonVariance_blockFoldedTransfer_ge_correlator_ratio heven_Lk0
    (le_refl 1) hMfine2 β hF_zs hF_cont).2.2.2.1
  have hT1_eq : blockFoldedTransfer Mfine 0 β 1 F_zm = foldedTransfer Mfine 0 β F_zm := rfl
  rw [hT1_eq] at hratio
  have hhalf_le :
      (1 / 2 : ℝ) * wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) ≤
        sliceConnectedCorrelator N Lk β F_zm 0 - sliceConnectedCorrelator N Lk β F_zm 1 := by
    have hvar0 : wilsonVariance N Lk β F_zm = sliceConnectedCorrelator N Lk β F_zm 0 := by
      unfold sliceConnectedCorrelator wilsonVariance
      simp_rw [Nat.cast_zero, timeShiftConfig_zero, sq]
    have hV1_nn : 0 ≤ wilsonVariance N Lk β (foldedTransfer Mfine 0 β F_zm) := by
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N Lk β))
    have hC2_le : sliceConnectedCorrelator N Lk β F_zm 2 ≤ sliceConnectedCorrelator N Lk β F_zm 0 :=
      sliceConnectedCorrelator_unit_antitone heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont
        (by omega : 0 ≤ 2) hMfine2
    have h2 : 2 * (sliceConnectedCorrelator N Lk β F_zm 1) ^ 2 ≤
        (sliceConnectedCorrelator N Lk β F_zm 0 + sliceConnectedCorrelator N Lk β F_zm 2) *
          wilsonVariance N Lk β (foldedTransfer Mfine 0 β F_zm) := by
      simpa only [mul_one] using hratio
    have hle2C0 : 2 * (sliceConnectedCorrelator N Lk β F_zm 1) ^ 2 ≤
        (2 * sliceConnectedCorrelator N Lk β F_zm 0) *
          wilsonVariance N Lk β (foldedTransfer Mfine 0 β F_zm) :=
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) hV1_nn)
    have hC1_le_C0 : sliceConnectedCorrelator N Lk β F_zm 1 ≤
        sliceConnectedCorrelator N Lk β F_zm 0 :=
      sliceConnectedCorrelator_unit_antitone heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont
        (by omega : 0 ≤ 1) (by omega : 1 ≤ Mfine)
    nlinarith [sq_nonneg (sliceConnectedCorrelator N Lk β F_zm 0 -
      sliceConnectedCorrelator N Lk β F_zm 1)]
  have hCt_le_C1 : ∀ {t : ℕ}, 1 ≤ t → t ≤ 2 * Mfine - 1 →
      sliceConnectedCorrelator N Lk β F_zm t ≤ sliceConnectedCorrelator N Lk β F_zm 1 := by
    intro t ht1 htmax
    by_cases hleM : t ≤ Mfine
    · exact sliceConnectedCorrelator_unit_antitone heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont
        ht1 hleM
    · rw [← sliceConnectedCorrelator_reflect_period heven_Lk0 β hF_zs (by omega : t ≤ 2 * Mfine)]
      exact sliceConnectedCorrelator_unit_antitone heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont
        (by omega : 1 ≤ 2 * Mfine - t) (by omega : 2 * Mfine - t ≤ Mfine)
  have h2k_tau_range : ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
      1 ≤ 2 ^ k * τ ∧ 2 ^ k * τ ≤ 2 * Mfine - 1 := by
    intro τ hτ1 hτmax
    refine ⟨by nlinarith, ?_⟩
    dsimp only [Mfine]
    have hM0_eq : M 0 = 2 * M_half 0 := heven_M 0
    have hle : 2 ^ k * τ ≤ 2 ^ k * (2 * M_half 0 - 1) :=
      Nat.mul_le_mul_left (2 ^ k) (by omega)
    have h2 : 2 ^ k * (2 * M_half 0 - 1) + 2 ^ k = 2 * (2 ^ k * M_half 0) := by
      have hMpos : 1 ≤ 2 * M_half 0 := by have := hMh2 0; omega
      calc 2 ^ k * (2 * M_half 0 - 1) + 2 ^ k
          = 2 ^ k * ((2 * M_half 0 - 1) + 1) := (Nat.mul_succ _ _).symm
        _ = 2 ^ k * (2 * M_half 0) := by rw [Nat.sub_add_cancel hMpos]
        _ = 2 * (2 ^ k * M_half 0) := by ring
    omega
  have h1k_full :
      1 ≤ k →
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) ∧
        (∀ {t : ℕ}, 1 ≤ t → t ≤ 2 * Mfine - 1 →
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            sliceConnectedCorrelator N Lk β F_zm 0 - sliceConnectedCorrelator N Lk β F_zm t) ∧
        (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm τ) := by
    intro hk1
    have hfl := coarseZeroMomentum_fluct_ge_pos_m47 hN hk1 heven_M hMh2 hβ_thr hlogLs
    have hfine : ∀ {t : ℕ}, 1 ≤ t → t ≤ 2 * Mfine - 1 →
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          sliceConnectedCorrelator N Lk β F_zm 0 - sliceConnectedCorrelator N Lk β F_zm t := by
      intro t ht1 htmax
      have hct := hCt_le_C1 ht1 htmax
      have hmul := mul_le_mul_of_nonneg_left hfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have halg : (1 / 2 : ℝ) * (((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2))) =
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) := by ring
      linarith
    refine ⟨hfl, hfine, fun {τ} hτ1 hτmax => ?_⟩
    rw [hcorr_pull 0, hcorr_pull τ, mul_zero]
    rcases h2k_tau_range hτ1 hτmax with ⟨ht1, htmax⟩
    exact hfine ht1 htmax
  have hall_fl :
      ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) := by
    by_cases hk1 : 1 ≤ k
    · have hfl := coarseZeroMomentum_fluct_ge_pos_m47 hN hk1 heven_M hMh2 hβ_thr hlogLs
      have hN2m1_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      have hle_const :
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hN2m1_nn (by positivity) (by nlinarith))
          (by positivity)
      exact hle_const.trans hfl
    · have hk0 : k = 0 := by omega
      subst hk0
      exact coarseZeroMomentum_fluct_ge_zero_m47 hN heven_M hMh2 hβ_thr hlogLs
  refine ⟨h1k_full, hall_fl, fun {τ} hτ1 hτmax => ?_⟩
  rw [hcorr_pull 0, hcorr_pull τ, mul_zero]
  rcases h2k_tau_range hτ1 hτmax with ⟨ht1, htmax⟩
  have hct := hCt_le_C1 ht1 htmax
  have hmul := mul_le_mul_of_nonneg_left hall_fl (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have halg : (1 / 2 : ℝ) * (((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2))) =
      ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) := by ring
  linarith

private theorem coarseZeroMomentum_variance_le_m47
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
    (1 / 2 : ℝ) * Real.sqrt V3_c ≤ weightedExpectation wk O_zm ∧
    weightedVariance wk O_zm ≤
      (2 * V3_c * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  classical
  intro Lk wk O_zm V3_c
  let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
  have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven_M α; have := hMh2 α; omega
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  have hβ0 : 0 ≤ β := le_of_lt hβ_pos
  have hV3_pos : 0 < V3_c := by
    dsimp only [V3_c]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by have := hM2 1; omega)
      (by have := hM2 2; omega)) (by have := hM2 3; omega))
  have hV3_ne : V3_c ≠ 0 := ne_of_gt hV3_pos
  have hsqrt_pos : 0 < Real.sqrt V3_c := Real.sqrt_pos.mpr hV3_pos
  have hsqrt_ne : Real.sqrt V3_c ≠ 0 := ne_of_gt hsqrt_pos
  have hsq_sqrt : (Real.sqrt V3_c) ^ 2 = V3_c := Real.sq_sqrt (le_of_lt hV3_pos)
  have hcard_V3 : ((Finset.univ : Finset (CoarseSpatial3D_m47 M)).card : ℝ) = V3_c := by
    dsimp only [CoarseSpatial3D_m47, V3_c]
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
    push_cast; ring
  rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
    ⟨hO_zs, hO_gauge, hO_cont⟩
  have hm45_2 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
    (N := N) (M := M)).2.1 k (heven_M 0) (hMh2 0) hβ0 hO_zs hO_gauge hO_cont
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hF_cont : Continuous F_zm := hO_cont.comp hcas.1.2.1
  let W12 : CoarseSpatial3D_m47 M → GaugeConfig N Lk → ℝ := fun z =>
    planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 2 (2 ^ k) (2 ^ k)
  let W13 : CoarseSpatial3D_m47 M → GaugeConfig N Lk → ℝ := fun z =>
    planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 3 (2 ^ k) (2 ^ k)
  let W23 : CoarseSpatial3D_m47 M → GaugeConfig N Lk → ℝ := fun z =>
    planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 2 3 (2 ^ k) (2 ^ k)
  have hFzm_pt : ∀ U : GaugeConfig N Lk,
      F_zm U =
        (1 / (3 * Real.sqrt V3_c)) *
          ∑ z : CoarseSpatial3D_m47 M, (W12 z U + W13 z U + W23 z U) := by
    intro U
    dsimp only [F_zm, O_zm, V3_c, Function.comp_apply]
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47 (pureRGDecimate k U)]
    simp_rw [zeroSliceCubic_pureRGDecimate_eq_three_planes_m47 k _ U]
    rw [← Finset.mul_sum]
    ring
  -- 1. Mean alignment `(1 / 2) * √V3_c ≤ weightedExpectation wk O_zm`:
  have hmean_ge : (1 / 2 : ℝ) * Real.sqrt V3_c ≤ weightedExpectation wk O_zm := by
    rw [hm45_2.1.1]
    change (1 / 2 : ℝ) * Real.sqrt V3_c ≤ wilsonExpectation N Lk β F_zm
    have hfn : F_zm = fun U =>
        (1 / (3 * Real.sqrt V3_c)) *
          ∑ z : CoarseSpatial3D_m47 M, (W12 z U + W13 z U + W23 z U) := funext hFzm_pt
    rw [hfn, wilsonExpectation_const_mul,
      wilsonExpectation_finset_sum_m47 β Finset.univ _
        (fun z _ => continuous_add_fn_m47
          (continuous_add_fn_m47
            (continuous_planarRectWilsonLoopRe _ 1 2 (2 ^ k) (2 ^ k))
            (continuous_planarRectWilsonLoopRe _ 1 3 (2 ^ k) (2 ^ k)))
          (continuous_planarRectWilsonLoopRe _ 2 3 (2 ^ k) (2 ^ k)))]
    have hper_z : ∀ z ∈ (Finset.univ : Finset (CoarseSpatial3D_m47 M)),
        (3 / 2 : ℝ) ≤ wilsonExpectation N Lk β (fun U => W12 z U + W13 z U + W23 z U) := by
      intro z _
      rw [wilsonExpectation_add β
          (continuous_add_fn_m47
            (continuous_planarRectWilsonLoopRe _ 1 2 (2 ^ k) (2 ^ k))
            (continuous_planarRectWilsonLoopRe _ 1 3 (2 ^ k) (2 ^ k)))
          (continuous_planarRectWilsonLoopRe _ 2 3 (2 ^ k) (2 ^ k)),
        wilsonExpectation_add β
          (continuous_planarRectWilsonLoopRe _ 1 2 (2 ^ k) (2 ^ k))
          (continuous_planarRectWilsonLoopRe _ 1 3 (2 ^ k) (2 ^ k))]
      have h12 := (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
        (by decide : (1 : Fin 4) < 2) (embedRGScaleSite k (embedZeroSliceSite z))).1
      have h13 := (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
        (by decide : (1 : Fin 4) < 3) (embedRGScaleSite k (embedZeroSliceSite z))).1
      have h23 := (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
        (by decide : (2 : Fin 4) < 3) (embedRGScaleSite k (embedZeroSliceSite z))).1
      change (3 / 2 : ℝ) ≤
        wilsonExpectation N Lk β
          (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 2 (2 ^ k) (2 ^ k)) +
        wilsonExpectation N Lk β
          (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 3 (2 ^ k) (2 ^ k)) +
        wilsonExpectation N Lk β
          (planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 2 3 (2 ^ k) (2 ^ k))
      linarith
    have hsum_ge : V3_c * (3 / 2 : ℝ) ≤
        ∑ z : CoarseSpatial3D_m47 M,
          wilsonExpectation N Lk β (fun U => W12 z U + W13 z U + W23 z U) := by
      calc V3_c * (3 / 2 : ℝ)
          = ∑ _z : CoarseSpatial3D_m47 M, (3 / 2 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_V3]
        _ ≤ ∑ z : CoarseSpatial3D_m47 M,
              wilsonExpectation N Lk β (fun U => W12 z U + W13 z U + W23 z U) :=
              Finset.sum_le_sum hper_z
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (3 * Real.sqrt V3_c))
    have halg : (1 / (3 * Real.sqrt V3_c)) * (V3_c * (3 / 2 : ℝ)) =
        (1 / 2 : ℝ) * Real.sqrt V3_c := by
      have h3v : V3_c * (3 / 2 : ℝ) = (Real.sqrt V3_c * Real.sqrt V3_c) * (3 / 2 : ℝ) := by
        rw [Real.mul_self_sqrt (le_of_lt hV3_pos)]
      rw [h3v]
      field_simp [hsqrt_ne]
    linarith
  -- 2. Quadratic concentration upper bound on `weightedVariance wk O_zm`:
  refine ⟨hmean_ge, ?_⟩
  rw [hm45_2.1.2.1]
  change wilsonVariance N Lk β F_zm ≤ _
  have hv_le := wilsonVariance_le_expect_sub_const_sq_m47 β hF_cont (Real.sqrt V3_c)
  let Qz : CoarseSpatial3D_m47 M → GaugeConfig N Lk → ℝ := fun z U =>
    (W12 z U - 1) ^ 2 + (W13 z U - 1) ^ 2 + (W23 z U - 1) ^ 2
  have hcW12 : ∀ z : CoarseSpatial3D_m47 M, Continuous (fun U => (W12 z U - 1) ^ 2) := fun z =>
    continuous_sq_fn_m47 (continuous_sub_fn_m47
      (continuous_planarRectWilsonLoopRe _ 1 2 (2 ^ k) (2 ^ k)) continuous_const)
  have hcW13 : ∀ z : CoarseSpatial3D_m47 M, Continuous (fun U => (W13 z U - 1) ^ 2) := fun z =>
    continuous_sq_fn_m47 (continuous_sub_fn_m47
      (continuous_planarRectWilsonLoopRe _ 1 3 (2 ^ k) (2 ^ k)) continuous_const)
  have hcW23 : ∀ z : CoarseSpatial3D_m47 M, Continuous (fun U => (W23 z U - 1) ^ 2) := fun z =>
    continuous_sq_fn_m47 (continuous_sub_fn_m47
      (continuous_planarRectWilsonLoopRe _ 2 3 (2 ^ k) (2 ^ k)) continuous_const)
  have hQz_cont : ∀ z : CoarseSpatial3D_m47 M, Continuous (Qz z) := fun z =>
    continuous_add_fn_m47 (continuous_add_fn_m47 (hcW12 z) (hcW13 z)) (hcW23 z)
  have hpt_sq_le : ∀ U : GaugeConfig N Lk,
      (F_zm U - Real.sqrt V3_c) ^ 2 ≤
        (1 / 3 : ℝ) * ∑ z : CoarseSpatial3D_m47 M, Qz z U := by
    intro U
    have hsum_3 : (∑ _z : CoarseSpatial3D_m47 M, (3 : ℝ)) = 3 * V3_c := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_V3]; ring
    have hdiff :
        F_zm U - Real.sqrt V3_c =
          (1 / (3 * Real.sqrt V3_c)) *
            ∑ z : CoarseSpatial3D_m47 M,
              ((W12 z U - 1) + (W13 z U - 1) + (W23 z U - 1)) := by
      rw [hFzm_pt U]
      have hsplit_sum :
          (∑ z : CoarseSpatial3D_m47 M, ((W12 z U - 1) + (W13 z U - 1) + (W23 z U - 1))) =
            (∑ z : CoarseSpatial3D_m47 M, (W12 z U + W13 z U + W23 z U)) - 3 * V3_c := by
        have hp : ∀ z : CoarseSpatial3D_m47 M,
            (W12 z U - 1) + (W13 z U - 1) + (W23 z U - 1) =
              (W12 z U + W13 z U + W23 z U) - 3 := fun _ => by ring
        simp_rw [hp]
        rw [Finset.sum_sub_distrib, hsum_3]
      rw [hsplit_sum]
      have h3v : 3 * V3_c = 3 * (Real.sqrt V3_c * Real.sqrt V3_c) := by
        rw [Real.mul_self_sqrt (le_of_lt hV3_pos)]
      rw [h3v]
      field_simp [hsqrt_ne]
    rw [hdiff, mul_pow]
    have hcs := sq_finset_sum_le_card_mul_sum_sq_m47
      (Finset.univ : Finset (CoarseSpatial3D_m47 M))
      (fun z => (W12 z U - 1) + (W13 z U - 1) + (W23 z U - 1))
    rw [hcard_V3] at hcs
    have h3sq : ∀ z ∈ (Finset.univ : Finset (CoarseSpatial3D_m47 M)),
        ((W12 z U - 1) + (W13 z U - 1) + (W23 z U - 1)) ^ 2 ≤ 3 * Qz z U := by
      intro z _
      dsimp only [Qz]
      nlinarith [sq_nonneg ((W12 z U - 1) - (W13 z U - 1)),
        sq_nonneg ((W12 z U - 1) - (W23 z U - 1)),
        sq_nonneg ((W13 z U - 1) - (W23 z U - 1))]
    have hcs2 :
        (∑ z : CoarseSpatial3D_m47 M,
          ((W12 z U - 1) + (W13 z U - 1) + (W23 z U - 1))) ^ 2 ≤
          V3_c * (3 * ∑ z : CoarseSpatial3D_m47 M, Qz z U) := by
      calc (∑ z : CoarseSpatial3D_m47 M,
            ((W12 z U - 1) + (W13 z U - 1) + (W23 z U - 1))) ^ 2
          ≤ V3_c * ∑ z : CoarseSpatial3D_m47 M,
              ((W12 z U - 1) + (W13 z U - 1) + (W23 z U - 1)) ^ 2 := hcs
        _ ≤ V3_c * ∑ z : CoarseSpatial3D_m47 M, (3 * Qz z U) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3sq) (le_of_lt hV3_pos)
        _ = V3_c * (3 * ∑ z : CoarseSpatial3D_m47 M, Qz z U) := by rw [← Finset.mul_sum]
    have hpref_nn : 0 ≤ (1 / (3 * Real.sqrt V3_c)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hcs2 hpref_nn
    have hcancel :
        (1 / (3 * Real.sqrt V3_c)) ^ 2 * (V3_c * (3 * ∑ z : CoarseSpatial3D_m47 M, Qz z U)) =
          (1 / 3 : ℝ) * ∑ z : CoarseSpatial3D_m47 M, Qz z U := by
      have hd : (1 / (3 * Real.sqrt V3_c)) ^ 2 = 1 / (9 * (Real.sqrt V3_c) ^ 2) := by
        field_simp [hsqrt_ne]; ring
      rw [hd, hsq_sqrt]
      field_simp [hV3_ne]
      ring
    linarith
  have hexp_mono :
      wilsonExpectation N Lk β (fun U => (F_zm U - Real.sqrt V3_c) ^ 2) ≤
        wilsonExpectation N Lk β (fun U => (1 / 3 : ℝ) * ∑ z : CoarseSpatial3D_m47 M, Qz z U) := by
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N Lk β))
    exact integral_mono
      ((((hF_cont.sub continuous_const).pow 2).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((continuous_const.mul (continuous_finsetSum _ fun z _ => hQz_cont z)).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt_sq_le U) (le_of_lt (boltzmannWeight_pos β U))
  rw [wilsonExpectation_const_mul,
    wilsonExpectation_finset_sum_m47 β Finset.univ Qz (fun z _ => hQz_cont z)] at hexp_mono
  let B_pl : ℝ := (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2
  have hQz_le : ∀ z ∈ (Finset.univ : Finset (CoarseSpatial3D_m47 M)),
      wilsonExpectation N Lk β (Qz z) ≤ 3 * B_pl := by
    intro z _
    dsimp only [Qz]
    rw [wilsonExpectation_add β (continuous_add_fn_m47 (hcW12 z) (hcW13 z)) (hcW23 z),
      wilsonExpectation_add β (hcW12 z) (hcW13 z)]
    have d12 := (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
      (by decide : (1 : Fin 4) < 2) (embedRGScaleSite k (embedZeroSliceSite z))).2
    have d13 := (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
      (by decide : (1 : Fin 4) < 3) (embedRGScaleSite k (embedZeroSliceSite z))).2
    have d23 := (planarRect_2pow_alignment_and_sq_defect_m47 hN k heven_M hMh2 hβ_thr hlogLs
      (by decide : (2 : Fin 4) < 3) (embedRGScaleSite k (embedZeroSliceSite z))).2
    dsimp only [W12, W13, W23, B_pl] at d12 d13 d23 ⊢
    linarith
  have hsum_Qz :
      (∑ z : CoarseSpatial3D_m47 M, wilsonExpectation N Lk β (Qz z)) ≤ V3_c * (3 * B_pl) := by
    calc (∑ z : CoarseSpatial3D_m47 M, wilsonExpectation N Lk β (Qz z))
        ≤ ∑ _z : CoarseSpatial3D_m47 M, (3 * B_pl) := Finset.sum_le_sum hQz_le
      _ = V3_c * (3 * B_pl) := by rw [Finset.sum_const, nsmul_eq_mul, hcard_V3]
  have htot : (1 / 3 : ℝ) * (V3_c * (3 * B_pl)) =
      (2 * V3_c * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
    dsimp only [B_pl]; ring
  linarith [mul_le_mul_of_nonneg_left hsum_Qz (by norm_num : (0 : ℝ) ≤ 1 / 3)]

private theorem mult_contraction_of_drop_m47
    {N k : ℕ} (hN : 2 ≤ N) {C0 Cτ β D χ_max : ℝ}
    (hβ : 0 < β) (hD : 0 < D) (hχ : 0 < χ_max)
    (hχ_ub : β ^ 2 * C0 ≤ χ_max)
    (hdrop : ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (D * (N : ℝ) ^ 2 * β ^ 2)) ≤ C0 - Cτ) :
    Cτ ≤ (1 - (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) / (D * (N : ℝ) ^ 2 * χ_max)) * C0 := by
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hχ_ne : χ_max ≠ 0 := ne_of_gt hχ
  have hC0_le : C0 / χ_max ≤ 1 / β ^ 2 := by
    rw [div_le_div_iff₀ hχ (sq_pos_of_pos hβ)]
    linarith
  have hc_nn : 0 ≤ (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) / (D * (N : ℝ) ^ 2) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hC0_le hc_nn
  have hL :
      ((((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) / (D * (N : ℝ) ^ 2)) * (C0 / χ_max) =
        ((((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) / (D * (N : ℝ) ^ 2 * χ_max)) * C0 := by
    field_simp [hD_ne, hNr_ne, hχ_ne]
  have hR :
      ((((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) / (D * (N : ℝ) ^ 2)) * (1 / β ^ 2) =
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (D * (N : ℝ) ^ 2 * β ^ 2)) := by
    field_simp [hD_ne, hNr_ne, hβ_ne]
  rw [hL, hR] at hmul
  linarith

private theorem coarseZeroMomentum_susc_and_mult_m47
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) :
    let Lk := rgScaleLattice k M
    let Mfine := 2 ^ k * M_half 0
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
    let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
    (1 / 2 : ℝ) * Real.sqrt V3_c ≤ weightedExpectation wk O_zm ∧
    weightedVariance wk O_zm ≤
      (2 * V3_c * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 ∧
    ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) ∧
    (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
      ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm τ) ∧
    ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      weightedVariance wk O_zm ∧
    weightedVariance wk O_zm ≤
      ∑ τ ∈ Finset.range (M 0), weightedConnectedCorrelator wk O_zm τ ∧
    (∀ {χ_max : ℝ}, 0 < χ_max → β ^ 2 * weightedVariance wk O_zm ≤ χ_max →
      ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
        weightedConnectedCorrelator wk O_zm τ ≤
          (1 - (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) /
              (5184 * (N : ℝ) ^ 2 * χ_max)) *
            weightedConnectedCorrelator wk O_zm 0) ∧
    (1 ≤ k →
      ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) ∧
      (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm τ) ∧
      ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        weightedVariance wk O_zm ∧
      (∀ {χ_max : ℝ}, 0 < χ_max → β ^ 2 * weightedVariance wk O_zm ≤ χ_max →
        ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
          weightedConnectedCorrelator wk O_zm τ ≤
            (1 - (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) /
                (1296 * (N : ℝ) ^ 2 * χ_max)) *
              weightedConnectedCorrelator wk O_zm 0)) := by
  intro Lk Mfine wk O_zm F_zm V3_c
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  have hβ0 : 0 ≤ β := le_of_lt hβ_pos
  rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
    ⟨hO_zs, hO_gauge, hO_cont⟩
  have hm45_2 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
    (N := N) (M := M)).2.1 k (heven_M 0) (hMh2 0) hβ0 hO_zs hO_gauge hO_cont
  have hvar_eq_C0 : weightedVariance wk O_zm = weightedConnectedCorrelator wk O_zm 0 := by
    rw [hm45_2.1.2.1, hm45_2.1.2.2 0, mul_zero]
    unfold sliceConnectedCorrelator wilsonVariance
    simp_rw [Nat.cast_zero, timeShiftConfig_zero, sq]
  rcases coarseZeroMomentum_variance_le_m47 hN k heven_M hMh2 hβ_thr hlogLs with
    ⟨hmean_ge, hvar_le⟩
  rcases coarseZeroMomentum_fluct_and_drop_ge_m47 hN k heven_M hMh2 hβ_thr hlogLs with
    ⟨h1k, hall_fl, hall_drop⟩
  have hM0_sub1 : 1 ≤ M 0 - 1 := by have := heven_M 0; have := hMh2 0; omega
  have hC_nn : ∀ τ : ℕ, 0 ≤ weightedConnectedCorrelator wk O_zm τ := hm45_2.2.1
  have hvar_all_ge :
      ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        weightedVariance wk O_zm := by
    have hd1 := hall_drop (τ := 1) le_rfl hM0_sub1
    have hc1 := hC_nn 1
    linarith
  have hvar_le_susc :
      weightedVariance wk O_zm ≤
        ∑ τ ∈ Finset.range (M 0), weightedConnectedCorrelator wk O_zm τ := by
    have h0_mem : (0 : ℕ) ∈ Finset.range (M 0) :=
      Finset.mem_range.mpr (by have := heven_M 0; have := hMh2 0; omega)
    rw [hvar_eq_C0]
    exact Finset.single_le_sum (fun τ _ => hC_nn τ) h0_mem
  refine ⟨hmean_ge, hvar_le, hall_fl, hall_drop, hvar_all_ge, hvar_le_susc,
    fun {_χ} hχ hχ_ub {_τ} hτ1 hτmax =>
      mult_contraction_of_drop_m47 hN hβ_pos (by norm_num) hχ
        (by rwa [← hvar_eq_C0]) (hall_drop hτ1 hτmax),
    fun hk1 => ?_⟩
  rcases h1k hk1 with ⟨hfl1, _, hdrop1⟩
  have hvar1_ge :
      ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        weightedVariance wk O_zm := by
    have hd1 := hdrop1 (τ := 1) le_rfl hM0_sub1
    have hc1 := hC_nn 1
    linarith
  exact ⟨hfl1, hdrop1, hvar1_ge,
    fun {_χ} hχ hχ_ub {_τ} hτ1 hτmax =>
      mult_contraction_of_drop_m47 hN hβ_pos (by norm_num) hχ
        (by rwa [← hvar_eq_C0]) (hdrop1 hτ1 hτmax)⟩

private theorem coarseZeroMomentum_quarterTorus_m47
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk1 : 1 ≤ k)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    (hM0_4 : M 0 = 4)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
    let T_zm : ℕ → GaugeConfig N Lk → ℝ :=
      fun r => blockFoldedTransfer (2 * (2 ^ k)) 0 β r F_zm
    wilsonVariance N Lk β (T_zm (2 ^ k)) =
      weightedConnectedCorrelator wk O_zm 2 ∧
    (∑ r ∈ Finset.range (2 ^ k),
      wilsonExpectation N Lk β (fun U => (T_zm r U - T_zm (r + 1) U) ^ 2)) =
      weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm 2 ∧
    ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      (∑ r ∈ Finset.range (2 ^ k),
        wilsonExpectation N Lk β (fun U => (T_zm r U - T_zm (r + 1) U) ^ 2)) ∧
    (∑ r ∈ Finset.range (2 ^ k),
      wilsonExpectation N Lk β (fun U => (T_zm r U - T_zm (r + 1) U) ^ 2)) ≤
      (2 * ((M 1 * M 2 * M 3 : ℕ) : ℝ) * ((256 : ℝ) ^ k) *
        Real.exp (stage1CancelRate N)) / β ^ 2 := by
  intro Lk wk O_zm F_zm T_zm
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  have hβ0 : 0 ≤ β := le_of_lt hβ_pos
  rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
    ⟨hO_zs, hO_gauge, hO_cont⟩
  have hm45_1 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
    (N := N) (M := M)).1 k
  have hm45_2 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
    (N := N) (M := M)).2.1 k (heven_M 0) (hMh2 0) hβ0 hO_zs hO_gauge hO_cont
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hF_zs : IsZeroSliceSpatialObservable F_zm := hm45_1.1 hO_zs
  have hF_cont : Continuous F_zm := hO_cont.comp hcas.1.2.1
  have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F_zm (gaugeTransform Γ U) = F_zm U := by
    intro Γ U
    rcases hcas.1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F_zm, O_zm, Function.comp_apply]
    rw [hγ, hO_gauge γ_c]
  let w0 := boltzmannWeight (N := N) (L := Lk) β
  have hw0_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hEk_eq : iteratedCondExpectation k w0 F_zm = O_zm :=
    funext (((hcas.2.1 (continuous_boltzmannWeight β) (boltzmannWeight_pos β) hw0_gauge).2.2.2.2.1
      (O := O_zm) hO_cont).2)
  have hFUV_zero :
      (fun U : GaugeConfig N Lk =>
        F_zm U - iteratedCondExpectation k w0 F_zm (pureRGDecimate k U)) =
      fun _ => (0 : ℝ) := by
    funext U; rw [hEk_eq]; dsimp only [F_zm, Function.comp_apply]; ring
  have huv_zero : iteratedExpectedUVVarianceSum k w0 F_zm = 0 := by
    have hv := (hcas.2.2 β hF_cont hF_gauge).2.1
    have hvar0 : wilsonVariance N Lk β (fun _ => (0 : ℝ)) = 0 := by
      unfold wilsonVariance wilsonExpectation
      simp only [zero_mul, MeasureTheory.integral_zero, zero_div, sub_self]
      norm_num
    rw [hFUV_zero, hvar0] at hv
    exact hv.symm
  have hcorr_zero :
      sliceConnectedCorrelator N Lk β (fun _ => (0 : ℝ)) (2 ^ k * 2) = 0 := by
    unfold sliceConnectedCorrelator wilsonExpectation
    simp only [zero_mul, MeasureTheory.integral_zero, zero_div, sub_self]
  have hslab := (multiscaleSlabCollarVariance_decomposition_and_macroscopicLag_stepRatio_bridge
    (N := N)).1.1 hk1 hM0_4 β hF_zs hF_gauge hF_cont
  dsimp only at hslab
  rcases hslab with ⟨hvarT, hsumT, _, _, _, _⟩
  rw [hFUV_zero, hEk_eq, hcorr_zero, add_zero] at hvarT
  rw [hFUV_zero, hEk_eq, huv_zero, hcorr_zero, sub_zero, add_zero] at hsumT
  have hvar_eq_C0 : weightedVariance wk O_zm = weightedConnectedCorrelator wk O_zm 0 := by
    rw [hm45_2.1.2.1, hm45_2.1.2.2 0, mul_zero]
    unfold sliceConnectedCorrelator wilsonVariance
    simp_rw [Nat.cast_zero, timeShiftConfig_zero, sq]
  rw [hvar_eq_C0] at hsumT
  rcases (coarseZeroMomentum_fluct_and_drop_ge_m47 hN k heven_M hMh2 hβ_thr hlogLs).1 hk1 with
    ⟨_, _, hdrop1⟩
  have hd2 := hdrop1 (τ := 2) (by decide) (by omega : 2 ≤ M 0 - 1)
  have hvar_le := (coarseZeroMomentum_variance_le_m47 hN k heven_M hMh2 hβ_thr hlogLs).2
  have hC2_nn : 0 ≤ weightedConnectedCorrelator wk O_zm 2 := hm45_2.2.1 2
  refine ⟨hvarT, hsumT, by linarith, ?_⟩
  rw [hvar_eq_C0] at hvar_le
  linarith

/-- **Flagship Theorem 2 (4D-Volume-Uniform `Ω_N(2^k / β²)` Coarse Zero-Momentum `0⁺⁺` Glueball
Susceptibility, `β²`-Cancelled Multiplicative Contraction, and Quarter-Torus `2^k`-Rung 3D Collar
Coercivity)**:
1. **Exact Axis-`1` Coarse-Backbone Dyson–Schwinger Casimir-Kernel Covariance Formula**:
   For every `1 ≤ N`, `k : ℕ`, `∀ α, 2 ≤ M α`, `β : ℝ`, `y : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)`,
   and `s < 2^k`, along the fine `t = 0` spatial link `e₀ = (shiftSiteN (embedRGScaleSite k (embedZeroSliceSite y)) 1 s, 1)`,
   `wilsonCovariance N (rgScaleLattice k M) β (O_zm ∘ pureRGDecimate k) (dsCasimirKernel β e₀)`
   equals `-(1 / (3 √(M_1 M_2 M_3))) ((N² - 1) / N) (⟨W_{12}(y)⟩ + ⟨W_{12}(y - e_2)⟩ + ⟨W_{13}(y)⟩ + ⟨W_{13}(y - e_3)⟩)`.
2. **4D-Volume-Uniform (`M`-Independent) `Ω_N(2^k / β²)` Positive-Time Correlator Drop, Variance &
   Susceptibility Lower Bounds, and `β²`-Cancelled Multiplicative Contraction**:
   For every `2 ≤ N`, scale depth `k : ℕ`, even coarse torus `M α = 2 * M_half α` (`2 ≤ M_half α`),
   `constructiveMultiscaleThreshold N k ≤ β`, and `∀ i : Fin 3, Real.log β ≤ rgScaleLattice k M i.succ`:
   - `(1 / 2) √(M_1 M_2 M_3) ≤ weightedExpectation wk O_zm`,
     `weightedVariance wk O_zm ≤ (2 (M_1 M_2 M_3) 256^k exp(stage1CancelRate N)) / β²`,
     `((2 : ℝ)^k) ((N² - 1) / (5184 N² β²)) ≤ weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm τ`
     across all `k : ℕ` and `1 ≤ τ ≤ M 0 - 1`, and for `1 ≤ k` (zero checkerboard loss),
     `((2 : ℝ)^k) ((N² - 1) / (648 N² β²)) ≤ ⟨(F_zm - foldedTransfer (2^k M_half 0) 0 β F_zm)²⟩_β`,
     `((2 : ℝ)^k) ((N² - 1) / (1296 N² β²)) ≤ weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm τ`
     (`1 ≤ τ ≤ M 0 - 1`), and
     `((2 : ℝ)^k) ((N² - 1) / (1296 N² β²)) ≤ weightedVariance wk O_zm ≤ ∑ τ ∈ Finset.range (M 0), weightedConnectedCorrelator wk O_zm τ`;
   - Whenever `0 < χ_max` and `β² * weightedVariance wk O_zm ≤ χ_max`, both `β⁻²` factors cancel
     identically to give the **`β`-independent** multiplicative contractions
     `weightedConnectedCorrelator wk O_zm τ ≤ (1 - (2^k (N² - 1)) / (5184 N² χ_max)) weightedConnectedCorrelator wk O_zm 0`
     (`∀ k : ℕ`, `1 ≤ τ ≤ M 0 - 1`) and
     `weightedConnectedCorrelator wk O_zm τ ≤ (1 - (2^k (N² - 1)) / (1296 N² χ_max)) weightedConnectedCorrelator wk O_zm 0`
     (`1 ≤ k`, `1 ≤ τ ≤ M 0 - 1`).
3. **Quarter-Torus (`M 0 = 4`, `1 ≤ k`) Macroscopic `2^k`-Rung 3D Slab Collar Fluctuation**:
   On `M 0 = 4` (`M α = 2 * M_half α`, `2 ≤ M_half α`, `1 ≤ k`), letting
   `T_zm r := blockFoldedTransfer (2 * 2^k) 0 β r (O_zm ∘ pureRGDecimate k)`:
   - `wilsonVariance N Lk β (T_zm (2^k)) = weightedConnectedCorrelator wk O_zm 2`,
   - `∑ r ∈ Finset.range (2^k), ⟨(T_zm r - T_zm (r + 1))²⟩_β = weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm 2`, and
   - `((2 : ℝ)^k) ((N² - 1) / (1296 N² β²)) ≤ ∑ r ∈ Finset.range (2^k), ⟨(T_zm r - T_zm (r + 1))²⟩_β ≤ (2 (M_1 M_2 M_3) 256^k exp(stage1CancelRate N)) / β²`. -/
theorem coarseZeroMomentumGlueball_2pow_susceptibility_and_collarCoercivity {N : ℕ} :
    (∀ (_hN1 : 1 ≤ N) (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, 2 ≤ M α) →
      ∀ (β : ℝ) (y : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) {s : ℕ}, s < 2 ^ k →
        let Lk := rgScaleLattice k M
        let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
        let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
        let e₀ : Link4D Lk := (shiftSiteN (embedRGScaleSite k (embedZeroSliceSite y)) 1 s, 1)
        let W12 : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N Lk → ℝ := fun z =>
          planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 2 (2 ^ k) (2 ^ k)
        let W13 : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N Lk → ℝ := fun z =>
          planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 3 (2 ^ k) (2 ^ k)
        wilsonCovariance N Lk β F_zm (dsCasimirKernel β e₀) =
          -(1 / (3 * Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ))) *
            (((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
            (wilsonExpectation N Lk β (W12 y) +
              wilsonExpectation N Lk β (W12 (y.1, y.2.1 - 1, y.2.2)) +
              wilsonExpectation N Lk β (W13 y) +
              wilsonExpectation N Lk β (W13 (y.1, y.2.1, y.2.2 - 1)))) ∧
    (2 ≤ N → ∀ (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, M α = 2 * M_half α) →
      (∀ α : Fin 4, 2 ≤ M_half α) →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
        let Lk := rgScaleLattice k M
        let Mfine := 2 ^ k * M_half 0
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
        let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
        let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
        let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
        (1 / 2 : ℝ) * Real.sqrt V3_c ≤ weightedExpectation wk O_zm ∧
        weightedVariance wk O_zm ≤
          (2 * V3_c * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 ∧
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) ∧
        (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm τ) ∧
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          weightedVariance wk O_zm ∧
        weightedVariance wk O_zm ≤
          ∑ τ ∈ Finset.range (M 0), weightedConnectedCorrelator wk O_zm τ ∧
        (∀ {χ_max : ℝ}, 0 < χ_max → β ^ 2 * weightedVariance wk O_zm ≤ χ_max →
          ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
            weightedConnectedCorrelator wk O_zm τ ≤
              (1 - (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) /
                  (5184 * (N : ℝ) ^ 2 * χ_max)) *
                weightedConnectedCorrelator wk O_zm 0) ∧
        (1 ≤ k →
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            wilsonExpectation N Lk β (fun U => (F_zm U - foldedTransfer Mfine 0 β F_zm U) ^ 2) ∧
          (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
            ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
              weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm τ) ∧
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            weightedVariance wk O_zm ∧
          (∀ {χ_max : ℝ}, 0 < χ_max → β ^ 2 * weightedVariance wk O_zm ≤ χ_max →
            ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
              weightedConnectedCorrelator wk O_zm τ ≤
                (1 - (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) /
                    (1296 * (N : ℝ) ^ 2 * χ_max)) *
                  weightedConnectedCorrelator wk O_zm 0))) ∧
    (2 ≤ N → ∀ {k : ℕ}, 1 ≤ k →
      ∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
        (∀ α : Fin 4, M α = 2 * M_half α) →
        (∀ α : Fin 4, 2 ≤ M_half α) →
        M 0 = 4 →
        ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
        (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
          let Lk := rgScaleLattice k M
          let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
          let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
          let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
          let T_zm : ℕ → GaugeConfig N Lk → ℝ :=
            fun r => blockFoldedTransfer (2 * (2 ^ k)) 0 β r F_zm
          wilsonVariance N Lk β (T_zm (2 ^ k)) =
            weightedConnectedCorrelator wk O_zm 2 ∧
          (∑ r ∈ Finset.range (2 ^ k),
            wilsonExpectation N Lk β (fun U => (T_zm r U - T_zm (r + 1) U) ^ 2)) =
            weightedConnectedCorrelator wk O_zm 0 - weightedConnectedCorrelator wk O_zm 2 ∧
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            (∑ r ∈ Finset.range (2 ^ k),
              wilsonExpectation N Lk β (fun U => (T_zm r U - T_zm (r + 1) U) ^ 2)) ∧
          (∑ r ∈ Finset.range (2 ^ k),
            wilsonExpectation N Lk β (fun U => (T_zm r U - T_zm (r + 1) U) ^ 2)) ≤
            (2 * ((M 1 * M 2 * M 3 : ℕ) : ℝ) * ((256 : ℝ) ^ k) *
              Real.exp (stage1CancelRate N)) / β ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hN1 k M _ hM2 β y s hs
    exact coarseZeroMomentum_dsCasimirKernel_cov_formula_m47 hN1 k hM2 β y ⟨s, hs⟩
  · intro hN k M M_half _ heven_M hMh2 β hβ_thr hlogLs
    exact coarseZeroMomentum_susc_and_mult_m47 hN k heven_M hMh2 hβ_thr hlogLs
  · intro hN k hk1 M M_half _ heven_M hMh2 hM0_4 β hβ_thr hlogLs
    exact coarseZeroMomentum_quarterTorus_m47 hN hk1 heven_M hMh2 hM0_4 hβ_thr hlogLs


/-! ## Section 3: All-Scale (`∀ k : ℕ`) Weak-Coupling (`2 ≤ β`) All-Time (`∀ τ : ℕ`) Strict
Positivity and Unconditional OS Step-Ratio Hierarchy of the Coarse Zero-Momentum `0⁺⁺` Glueball
Correlator -/

private theorem plaquette_re_div_le_one_m47
    {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    (plaquetteHolonomy U p).1.trace.re / (N : ℝ) ≤ 1 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |(plaquetteHolonomy U p).1.trace.re / (N : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
    exact abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
  exact (abs_le.mp habs).2

private theorem plaquette_re_div_oneCfg_eq_one_m47
    {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (p : Plaquette4D L) :
    (plaquetteHolonomy (fun _ : Link4D L => (1 : SUN N)) p).1.trace.re / (N : ℝ) = 1 := by
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : plaquetteHolonomy (fun _ : Link4D L => (1 : SUN N)) p = 1 := by
    unfold plaquetteHolonomy; simp
  rw [hp1]
  change ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re / (N : ℝ) = 1
  rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  exact div_self hNr_ne

private theorem coarseZeroMomentum_nonconstant_and_correlator_zero_pos_m47
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (hM2 : ∀ α : Fin 4, 2 ≤ M α) :
    let Lk := rgScaleLattice k M
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
    (∃ V₁ V₂ : GaugeConfig N M, O_zm V₁ ≠ O_zm V₂) ∧
    (∃ U₁ U₂ : GaugeConfig N Lk, F_zm U₁ ≠ F_zm U₂) ∧
    ∀ β : ℝ, 0 < sliceConnectedCorrelator N Lk β F_zm 0 := by
  classical
  intro Lk O_zm F_zm
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let V₁ : GaugeConfig N M := fun _ => 1
  have hsum3 :
      ∀ g : { q : Fin 3 × Fin 3 // q.1 < q.2 } → ℝ,
        (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, g q) =
          g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ + g ⟨(1, 2), by decide⟩ := by
    intro g
    have huniv : (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  have hdiv3 :
      ∀ a b c : ℝ,
        (a + b + c) / (3 * (N : ℝ)) =
          (1 / 3 : ℝ) * (a / (N : ℝ) + b / (N : ℝ) + c / (N : ℝ)) :=
    fun _ _ _ => by ring
  have hcubic_V1 : ∀ z : CoarseSpatial3D_m47 M,
      zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) V₁ = 1 := by
    intro z
    unfold zeroSliceCubicScalarPlaquette
    rw [hsum3, hdiv3,
      plaquette_re_div_oneCfg_eq_one_m47 hN1,
      plaquette_re_div_oneCfg_eq_one_m47 hN1,
      plaquette_re_div_oneCfg_eq_one_m47 hN1]
    ring
  have hcubic_le1 : ∀ (V : GaugeConfig N M) (z : CoarseSpatial3D_m47 M),
      zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) V ≤ 1 := by
    intro V z
    unfold zeroSliceCubicScalarPlaquette
    rw [hsum3, hdiv3]
    have h1 := plaquette_re_div_le_one_m47 hN1 V
      (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z) ⟨(0, 1), by decide⟩)
    have h2 := plaquette_re_div_le_one_m47 hN1 V
      (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z) ⟨(0, 2), by decide⟩)
    have h3 := plaquette_re_div_le_one_m47 hN1 V
      (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z) ⟨(1, 2), by decide⟩)
    linarith
  let z₀ : CoarseSpatial3D_m47 M := (0, 0, 0)
  have hpl12_eq :
      zeroSlicePlaquette12 (embedZeroSliceSite z₀) =
        zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z₀) ⟨(0, 1), by decide⟩ :=
    Subtype.ext (Prod.ext (by ext α; fin_cases α <;> rfl) rfl)
  rcases zeroSliceSpatialPlaquette_nonconstant (N := N) hN hM2 (embedZeroSliceSite z₀) with
    ⟨Ua, Ub, hne_ab⟩
  have hex_lt1 : ∃ V₂ : GaugeConfig N M,
      zeroSliceSpatialPlaquette (embedZeroSliceSite z₀) V₂ < 1 := by
    have ha_le : zeroSliceSpatialPlaquette (embedZeroSliceSite z₀) Ua ≤ 1 :=
      plaquette_re_div_le_one_m47 hN1 Ua _
    have hb_le : zeroSliceSpatialPlaquette (embedZeroSliceSite z₀) Ub ≤ 1 :=
      plaquette_re_div_le_one_m47 hN1 Ub _
    by_cases ha1 : zeroSliceSpatialPlaquette (embedZeroSliceSite z₀) Ua < 1
    · exact ⟨Ua, ha1⟩
    · have ha_eq : zeroSliceSpatialPlaquette (embedZeroSliceSite z₀) Ua = 1 := by linarith
      have hb_ne1 : zeroSliceSpatialPlaquette (embedZeroSliceSite z₀) Ub ≠ 1 := fun h =>
        hne_ab (ha_eq.trans h.symm)
      exact ⟨Ub, lt_of_le_of_ne hb_le hb_ne1⟩
  rcases hex_lt1 with ⟨V₂, hV₂_lt⟩
  have hcubic_z0_lt :
      zeroSliceCubicScalarPlaquette (embedZeroSliceSite z₀) V₂ < 1 := by
    unfold zeroSliceCubicScalarPlaquette
    rw [hsum3, hdiv3]
    have h1 :
        (plaquetteHolonomy V₂
          (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z₀) ⟨(0, 1), by decide⟩)).1.trace.re /
          (N : ℝ) < 1 := by
      rw [← hpl12_eq]; exact hV₂_lt
    have h2 := plaquette_re_div_le_one_m47 hN1 V₂
      (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z₀) ⟨(0, 2), by decide⟩)
    have h3 := plaquette_re_div_le_one_m47 hN1 V₂
      (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite z₀) ⟨(1, 2), by decide⟩)
    linarith
  have hsum_lt :
      (∑ z : CoarseSpatial3D_m47 M,
        zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) V₂) <
      (∑ z : CoarseSpatial3D_m47 M,
        zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) V₁) := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun z => zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) V₂) (Finset.mem_univ z₀),
      ← Finset.add_sum_erase Finset.univ
        (fun z => zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) V₁) (Finset.mem_univ z₀)]
    have hrest :
        (∑ z ∈ Finset.univ.erase z₀,
          zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) V₂) ≤
        (∑ z ∈ Finset.univ.erase z₀,
          zeroSliceCubicScalarPlaquette (embedZeroSliceSite z) V₁) :=
      Finset.sum_le_sum fun z _ => by rw [hcubic_V1 z]; exact hcubic_le1 V₂ z
    have hhead :
        zeroSliceCubicScalarPlaquette (embedZeroSliceSite z₀) V₂ <
          zeroSliceCubicScalarPlaquette (embedZeroSliceSite z₀) V₁ := by
      rw [hcubic_V1 z₀]; exact hcubic_z0_lt
    linarith
  have hV3_pos : (0 : ℝ) < ((M 1 * M 2 * M 3 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos
      (Nat.mul_pos (by have := hM2 1; omega) (by have := hM2 2; omega))
      (by have := hM2 3; omega))
  have hO_ne : O_zm V₁ ≠ O_zm V₂ := by
    intro heq
    have hlt : O_zm V₂ < O_zm V₁ := by
      dsimp only [O_zm]
      rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47 V₂,
        sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47 V₁]
      exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr (Real.sqrt_pos.mpr hV3_pos))
    linarith
  have hprolong_sec :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.2.2.1
  have hF_ne : F_zm (prolongRGScale k V₁) ≠ F_zm (prolongRGScale k V₂) := by
    dsimp only [F_zm, Function.comp_apply]
    rw [hprolong_sec V₁, hprolong_sec V₂]
    exact hO_ne
  have hF_cont : Continuous F_zm :=
    sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47.2.2.comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)).1.2.1
  exact ⟨⟨V₁, V₂, hO_ne⟩, ⟨prolongRGScale k V₁, prolongRGScale k V₂, hF_ne⟩,
    fun β => sliceConnectedCorrelator_zero_pos_of_nonconstant β hF_cont
      ⟨prolongRGScale k V₁, prolongRGScale k V₂, hF_ne⟩⟩

private def signedLinkEval_m47 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (step : Link4D L × Bool) : SUN N :=
  if step.2 then (U step.1)⁻¹ else U step.1

private def signedLinkProd_m47 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) : List (Link4D L × Bool) → SUN N
  | [] => 1
  | step :: rest => signedLinkEval_m47 U step * signedLinkProd_m47 U rest

private theorem signedLinkProd_append_m47 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (l₁ l₂ : List (Link4D L × Bool)) :
    signedLinkProd_m47 U (l₁ ++ l₂) = signedLinkProd_m47 U l₁ * signedLinkProd_m47 U l₂ := by
  induction l₁ with
  | nil => simp [signedLinkProd_m47]
  | cons s rest ih => simp only [List.cons_append, signedLinkProd_m47, ih, mul_assoc]

private def reverseInvList_m47 {L : Fin 4 → ℕ} :
    List (Link4D L × Bool) → List (Link4D L × Bool)
  | [] => []
  | (e, b) :: rest => reverseInvList_m47 rest ++ [(e, !b)]

private theorem signedLinkProd_reverseInvList_m47 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (l : List (Link4D L × Bool)) :
    signedLinkProd_m47 U (reverseInvList_m47 l) = (signedLinkProd_m47 U l)⁻¹ := by
  induction l with
  | nil => simp [reverseInvList_m47, signedLinkProd_m47]
  | cons s rest ih =>
      rcases s with ⟨e, b⟩
      simp only [reverseInvList_m47, signedLinkProd_append_m47, ih, signedLinkProd_m47, mul_one,
        _root_.mul_inv_rev]
      congr 1
      cases b <;> simp [signedLinkEval_m47]

private theorem map_fst_reverseInvList_m47 {L : Fin 4 → ℕ}
    (l : List (Link4D L × Bool)) :
    (reverseInvList_m47 l).map Prod.fst = (l.map Prod.fst).reverse := by
  induction l with
  | nil => rfl
  | cons s rest ih => rcases s with ⟨e, b⟩; simp [reverseInvList_m47, ih]

private def forwardEdgeList_m47 {L : Fin 4 → ℕ} (z : Site4D L) (μ : Fin 4) :
    ℕ → List (Link4D L × Bool)
  | 0 => []
  | m + 1 => forwardEdgeList_m47 z μ m ++ [((shiftSiteN z μ m, μ), false)]

private theorem signedLinkProd_forwardEdgeList_m47 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (z : Site4D L) (μ : Fin 4) (m : ℕ) :
    signedLinkProd_m47 U (forwardEdgeList_m47 z μ m) = lineHolonomy z μ m U := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [forwardEdgeList_m47, signedLinkProd_append_m47, ih, signedLinkProd_m47,
        signedLinkEval_m47, Bool.false_eq_true, ↓reduceIte, mul_one]
      rfl

private theorem mem_map_fst_forwardEdgeList_m47 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ : Fin 4) (m : ℕ) (e : Link4D L) :
    e ∈ (forwardEdgeList_m47 z μ m).map Prod.fst ↔
      ∃ i < m, e = (shiftSiteN z μ i, μ) := by
  induction m with
  | zero => simp [forwardEdgeList_m47]
  | succ m ih =>
      simp only [forwardEdgeList_m47, List.map_append, List.mem_append, ih, List.map_cons,
        List.map_nil, List.mem_singleton]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨m, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, rfl⟩
        · exact Or.inr rfl

private theorem zmod_natCast_inj_of_lt_m47 {K : ℕ} [NeZero K]
    {a b : ℕ} (ha : a < K) (hb : b < K)
    (heq : (a : ZMod K) = (b : ZMod K)) : a = b := by
  have hva := ZMod.val_natCast_of_lt ha
  have hvb := ZMod.val_natCast_of_lt hb
  rw [← hva, ← hvb, heq]

private theorem nodup_map_fst_forwardEdgeList_m47 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (z : Site4D L) (μ : Fin 4) {m : ℕ} (hm : m ≤ L μ) :
    ((forwardEdgeList_m47 z μ m).map Prod.fst).Nodup := by
  induction m with
  | zero => simp [forwardEdgeList_m47]
  | succ m ih =>
      simp only [forwardEdgeList_m47, List.map_append, List.map_cons, List.map_nil,
        List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self, true_and]
      refine ⟨ih (by omega), ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rw [mem_map_fst_forwardEdgeList_m47] at hx
      rcases hx with ⟨i, hi, rfl⟩
      intro heq
      have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
      simp only [shiftSiteN_coord_self_m47, add_right_inj] at hcoord
      have him : i = m := zmod_natCast_inj_of_lt_m47 (by omega) (by omega) hcoord
      omega

private def rectBoundaryList_m47 {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) : List (Link4D L × Bool) :=
  (forwardEdgeList_m47 x₀ μ R ++ forwardEdgeList_m47 (shiftSiteN x₀ μ R) ν T) ++
    (reverseInvList_m47 (forwardEdgeList_m47 (shiftSiteN x₀ ν T) μ R) ++
      reverseInvList_m47 (forwardEdgeList_m47 x₀ ν T))

private theorem signedLinkProd_rectBoundaryList_m47 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) :
    signedLinkProd_m47 U (rectBoundaryList_m47 x₀ μ ν R T) =
      planarRectLoopHolonomy x₀ μ ν R T U := by
  unfold rectBoundaryList_m47 planarRectLoopHolonomy
  simp only [signedLinkProd_append_m47, signedLinkProd_forwardEdgeList_m47,
    signedLinkProd_reverseInvList_m47, mul_assoc]

private theorem rectBoundaryList_ne_nil_m47 {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) {R T : ℕ} (hR1 : 1 ≤ R) :
    rectBoundaryList_m47 x₀ μ ν R T ≠ [] := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hR1
  rw [add_comm 1 r]
  unfold rectBoundaryList_m47 forwardEdgeList_m47
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  omega

private theorem nodup_map_fst_rectBoundaryList_m47 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (_hR1 : 1 ≤ R) (hRL : R < L μ) (_hT1 : 1 ≤ T) (hTL : T < L ν) :
    ((rectBoundaryList_m47 x₀ μ ν R T).map Prod.fst).Nodup := by
  unfold rectBoundaryList_m47
  simp only [List.map_append, map_fst_reverseInvList_m47]
  have hnbot := nodup_map_fst_forwardEdgeList_m47 x₀ μ (le_of_lt hRL)
  have hnright := nodup_map_fst_forwardEdgeList_m47 (shiftSiteN x₀ μ R) ν (le_of_lt hTL)
  have hntop : (((forwardEdgeList_m47 (shiftSiteN x₀ ν T) μ R).map Prod.fst).reverse).Nodup :=
    List.nodup_reverse.mpr
      (nodup_map_fst_forwardEdgeList_m47 (shiftSiteN x₀ ν T) μ (le_of_lt hRL))
  have hnleft : (((forwardEdgeList_m47 x₀ ν T).map Prod.fst).reverse).Nodup :=
    List.nodup_reverse.mpr
      (nodup_map_fst_forwardEdgeList_m47 x₀ ν (le_of_lt hTL))
  have h12 : ((forwardEdgeList_m47 x₀ μ R).map Prod.fst ++
      (forwardEdgeList_m47 (shiftSiteN x₀ μ R) ν T).map Prod.fst).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnbot, hnright, fun e₁ h1 e₂ h2 heq => ?_⟩
    rcases (mem_map_fst_forwardEdgeList_m47 _ _ _ _).mp h1 with ⟨_, _, rfl⟩
    rcases (mem_map_fst_forwardEdgeList_m47 _ _ _ _).mp h2 with ⟨_, _, rfl⟩
    exact hμν (congrArg Prod.snd heq)
  have h34 : ((((forwardEdgeList_m47 (shiftSiteN x₀ ν T) μ R).map Prod.fst).reverse) ++
      (((forwardEdgeList_m47 x₀ ν T).map Prod.fst).reverse)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hntop, hnleft, fun e₁ h1 e₂ h2 heq => ?_⟩
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m47] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, rfl⟩
    exact hμν (congrArg Prod.snd heq)
  rw [List.nodup_append]
  refine ⟨h12, h34, fun e₁ h12m e₂ h34m heq => ?_⟩
  rw [List.mem_append] at h12m h34m
  rcases h12m with hbot | hright <;> rcases h34m with htop | hleft
  · rw [mem_map_fst_forwardEdgeList_m47] at hbot
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m47] at htop
    rcases hbot with ⟨i₁, _, rfl⟩
    rcases htop with ⟨i₂, _, rfl⟩
    have hcoord := congrArg (fun l : Link4D L => l.1 ν) heq
    simp only [shiftSiteN_coord_other_m47 _ μ ν hμν.symm, shiftSiteN_coord_self_m47] at hcoord
    have hT0 : ((0 : ℕ) : ZMod (L ν)) = (T : ZMod (L ν)) := by
      have := congrArg (fun z => z - x₀ ν) hcoord
      simpa using this
    have := zmod_natCast_inj_of_lt_m47 (K := L ν) (by omega) hTL hT0
    omega
  · rw [mem_map_fst_forwardEdgeList_m47] at hbot
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m47] at hleft
    rcases hbot with ⟨_, _, rfl⟩
    rcases hleft with ⟨_, _, rfl⟩
    exact hμν (congrArg Prod.snd heq)
  · rw [mem_map_fst_forwardEdgeList_m47] at hright
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m47] at htop
    rcases hright with ⟨_, _, rfl⟩
    rcases htop with ⟨_, _, rfl⟩
    exact hμν.symm (congrArg Prod.snd heq)
  · rw [mem_map_fst_forwardEdgeList_m47] at hright
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m47] at hleft
    rcases hright with ⟨j₁, _, rfl⟩
    rcases hleft with ⟨j₂, _, rfl⟩
    have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
    simp only [shiftSiteN_coord_other_m47 _ ν μ hμν, shiftSiteN_coord_self_m47] at hcoord
    have hR0 : (R : ZMod (L μ)) = ((0 : ℕ) : ZMod (L μ)) := by
      have := congrArg (fun z => z - x₀ μ) hcoord
      simpa using this
    have := zmod_natCast_inj_of_lt_m47 (K := L μ) hRL (by omega) hR0
    omega

private theorem rectBoundaryList_mem_zeroSlice_m47 {L : Fin 4 → ℕ}
    {x₀ : Site4D L} (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (R T : ℕ) :
    ∀ s ∈ rectBoundaryList_m47 x₀ μ ν R T,
      s.1.1 0 = 0 ∧ s.1.2 ≠ 0 := by
  intro s hs
  have hfst : s.1 ∈ (rectBoundaryList_m47 x₀ μ ν R T).map Prod.fst :=
    List.mem_map_of_mem (f := Prod.fst) hs
  unfold rectBoundaryList_m47 at hfst
  simp only [List.map_append, map_fst_reverseInvList_m47, List.mem_append,
    List.mem_reverse, mem_map_fst_forwardEdgeList_m47] at hfst
  rcases hfst with (⟨i, _, h1⟩ | ⟨j, _, h2⟩) | (⟨i, _, h3⟩ | ⟨j, _, h4⟩)
  · rw [h1]; dsimp only
    exact ⟨by rw [shiftSiteN_coord_other_m47 _ μ 0 hμ0.symm, hx0], hμ0⟩
  · rw [h2]; dsimp only
    exact ⟨by rw [shiftSiteN_coord_other_m47 _ ν 0 hν0.symm,
      shiftSiteN_coord_other_m47 _ μ 0 hμ0.symm, hx0], hν0⟩
  · rw [h3]; dsimp only
    exact ⟨by rw [shiftSiteN_coord_other_m47 _ μ 0 hμ0.symm,
      shiftSiteN_coord_other_m47 _ ν 0 hν0.symm, hx0], hμ0⟩
  · rw [h4]; dsimp only
    exact ⟨by rw [shiftSiteN_coord_other_m47 _ ν 0 hν0.symm, hx0], hν0⟩

private theorem sun_inv_entry_eq_star_m47 {N : ℕ} (W : SUN N) (i j : Fin N) :
    ((W⁻¹).1 i j) = star (W.1 j i) := by
  have hu : W.1 * star W.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hinv : (W⁻¹).1 * W.1 = 1 := congrArg Subtype.val (inv_mul_cancel W)
  have hmat : (W⁻¹).1 = star W.1 := by
    calc (W⁻¹).1 = (W⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = (W⁻¹).1 * (W.1 * star W.1) := by rw [hu]
      _ = ((W⁻¹).1 * W.1) * star W.1 := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * star W.1 := by rw [hinv]
      _ = star W.1 := Matrix.one_mul _
  rw [hmat, Matrix.star_apply]

private theorem pcOfZeroSliceLink_inj_m47 {L : Fin 4 → ℕ} (Mf : ℕ)
    {y₁ y₂ : Site4D L} {hy1 : y₁ 0 = 0} {hy2 : y₂ 0 = 0}
    {μ₁ μ₂ : Fin 4} {hμ1 : μ₁ ≠ 0} {hμ2 : μ₂ ≠ 0}
    (heq : pcOfZeroSliceLink Mf y₁ hy1 hμ1 = pcOfZeroSliceLink Mf y₂ hy2 hμ2) :
    (y₁, μ₁) = (y₂, μ₂) := by
  have h1 : (pcOfZeroSliceLink Mf y₁ hy1 hμ1).1.1.1 =
      (pcOfZeroSliceLink Mf y₂ hy2 hμ2).1.1.1 :=
    congrArg (fun pc : CrossingPlaqSub Mf L => pc.1.1.1) heq
  have h2 : (pcOfZeroSliceLink Mf y₁ hy1 hμ1).1.1.2.2 =
      (pcOfZeroSliceLink Mf y₂ hy2 hμ2).1.1.2.2 :=
    congrArg (fun pc : CrossingPlaqSub Mf L => pc.1.1.2.2) heq
  exact Prod.ext h1 h2

private theorem signedLinkEval_entry_cPart_univ_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    [DecidableEq (SubCrossEntryIdx N Mf L Finset.univ)]
    (step : Link4D L × Bool) (he0 : step.1.1 0 = 0) (heμ : step.1.2 ≠ 0)
    (i j : Fin N) (p : Fin 2) :
    ∃ (sgn : ℝ) (γ : SubCrossEntryIdx N Mf L Finset.univ),
      γ.1.1 = pcOfZeroSliceLink Mf step.1.1 he0 heμ ∧
      ∀ uP : LinkPosSub Mf L → SUN N,
        cPart p
          ((signedLinkEval_m47
              (timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))) step).1 i j) =
          sgn * subCrossEntryFn heven hMf2 γ uP := by
  rcases step with ⟨⟨y, μ⟩, inv⟩
  dsimp only at he0 heμ ⊢
  let pc := pcOfZeroSliceLink Mf y he0 heμ
  have hpc : pc ∈ (Finset.univ : Finset (CrossingPlaqSub Mf L)) := Finset.mem_univ pc
  cases inv
  · refine ⟨1, (⟨pc, hpc⟩, i, j, p), rfl, fun uP => ?_⟩
    unfold signedLinkEval_m47 subCrossEntryFn crossEntryFn
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [shifted_pairLinkCfg_zeroSliceLink heven hMf2 uP y he0 heμ]
  · by_cases hp0 : p = 0
    · subst hp0
      refine ⟨1, (⟨pc, hpc⟩, j, i, 0), rfl, fun uP => ?_⟩
      unfold signedLinkEval_m47 subCrossEntryFn crossEntryFn
      simp only [↓reduceIte, one_mul]
      rw [shifted_pairLinkCfg_zeroSliceLink heven hMf2 uP y he0 heμ,
        sun_inv_entry_eq_star_m47]
      dsimp only [pc]; simp [cPart]
    · have hp1 : p = 1 := by fin_cases p <;> tauto
      subst hp1
      refine ⟨-1, (⟨pc, hpc⟩, j, i, 1), rfl, fun uP => ?_⟩
      unfold signedLinkEval_m47 subCrossEntryFn crossEntryFn
      simp only [↓reduceIte]
      rw [shifted_pairLinkCfg_zeroSliceLink heven hMf2 uP y he0 heμ,
        sun_inv_entry_eq_star_m47]
      dsimp only [pc]; simp [cPart]

private theorem signedLinkProd_entry_monomial_expansion_univ_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    [DecidableEq (SubCrossEntryIdx N Mf L Finset.univ)] :
    ∀ (l : List (Link4D L × Bool)),
      l ≠ [] →
      (l.map Prod.fst).Nodup →
      (∀ s ∈ l, s.1.1 0 = 0 ∧ s.1.2 ≠ 0) →
      ∀ (i₀ j₀ : Fin N) (p : Fin 2),
        ∃ terms : List (ℝ × Finset (SubCrossEntryIdx N Mf L Finset.univ)),
          (∀ t ∈ terms,
            ∀ γ ∈ t.2, ∃ s ∈ l, ∃ (he0 : s.1.1 0 = 0) (heμ : s.1.2 ≠ 0),
              γ.1.1 = pcOfZeroSliceLink Mf s.1.1 he0 heμ) ∧
          ∀ uP : LinkPosSub Mf L → SUN N,
            cPart p
              ((signedLinkProd_m47
                  (timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))) l).1 i₀ j₀) =
              (terms.map (fun t =>
                t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons s rest ih =>
      intro _ hnd hzs i₀ j₀ p
      rcases hzs s List.mem_cons_self with ⟨hs0, hsμ⟩
      by_cases hrest_nil : rest = []
      · subst hrest_nil
        rcases signedLinkEval_entry_cPart_univ_m47 heven hMf2 s hs0 hsμ i₀ j₀ p with
          ⟨sgn, γ₀, hγpc, heval⟩
        refine ⟨[(sgn, {γ₀})], ?_, ?_⟩
        · intro t ht γ hγ
          rw [List.mem_singleton] at ht; subst ht
          rw [Finset.mem_singleton] at hγ; subst hγ
          exact ⟨s, List.mem_cons_self, hs0, hsμ, hγpc⟩
        · intro uP
          simp only [signedLinkProd_m47, mul_one, List.map_cons, List.map_nil,
            Finset.prod_singleton, List.sum_cons, List.sum_nil, add_zero]
          exact heval uP
      · rw [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hs_not_in_rest, hnd_rest⟩
        have hzs_rest : ∀ s' ∈ rest, s'.1.1 0 = 0 ∧ s'.1.2 ≠ 0 :=
          fun s' hs' => hzs s' (List.mem_cons_of_mem s hs')
        choose sgnA0 γA0 hpcA0 hevalA0 using fun k : Fin N =>
          signedLinkEval_entry_cPart_univ_m47 heven hMf2 s hs0 hsμ i₀ k 0
        choose sgnA1 γA1 hpcA1 hevalA1 using fun k : Fin N =>
          signedLinkEval_entry_cPart_univ_m47 heven hMf2 s hs0 hsμ i₀ k 1
        choose T0 hdomT0 hevalT0 using fun k : Fin N =>
          ih hrest_nil hnd_rest hzs_rest k j₀ 0
        choose T1 hdomT1 hevalT1 using fun k : Fin N =>
          ih hrest_nil hnd_rest hzs_rest k j₀ 1
        let mkPairList : Fin N → List (ℝ × Finset (SubCrossEntryIdx N Mf L Finset.univ)) := fun k =>
          if p = 0 then
            (T0 k).map (fun t => (sgnA0 k * t.1, insert (γA0 k) t.2)) ++
              (T1 k).map (fun t => (-(sgnA1 k * t.1), insert (γA1 k) t.2))
          else
            (T1 k).map (fun t => (sgnA0 k * t.1, insert (γA0 k) t.2)) ++
              (T0 k).map (fun t => (sgnA1 k * t.1, insert (γA1 k) t.2))
        let allTerms := (List.finRange N).flatMap mkPairList
        have hnot_mem_J : ∀ (γh : SubCrossEntryIdx N Mf L Finset.univ),
            γh.1.1 = pcOfZeroSliceLink Mf s.1.1 hs0 hsμ →
            ∀ {J : Finset (SubCrossEntryIdx N Mf L Finset.univ)},
              (∀ γ ∈ J, ∃ s' ∈ rest, ∃ (he0 : s'.1.1 0 = 0) (heμ : s'.1.2 ≠ 0),
                γ.1.1 = pcOfZeroSliceLink Mf s'.1.1 he0 heμ) →
              γh ∉ J := by
          intro γh hγh J hJ hmem
          rcases hJ γh hmem with ⟨s', hs'_mem, he0', heμ', hpc'⟩
          have hlink_eq : (s.1.1, s.1.2) = (s'.1.1, s'.1.2) :=
            pcOfZeroSliceLink_inj_m47 Mf (hγh.symm.trans hpc')
          have hfst_eq : s.1 = s'.1 := Prod.ext (congrArg Prod.fst hlink_eq)
            (congrArg Prod.snd hlink_eq)
          exact hs_not_in_rest (hfst_eq ▸ List.mem_map_of_mem (f := Prod.fst) hs'_mem)
        refine ⟨allTerms, ?_, ?_⟩
        · intro t ht γ hγ
          dsimp only [allTerms] at ht
          rw [List.mem_flatMap] at ht
          rcases ht with ⟨k, _, htk⟩
          dsimp only [mkPairList] at htk
          by_cases hp0 : p = 0 <;>
            simp only [hp0, ↓reduceIte, List.mem_append, List.mem_map] at htk
          · rcases htk with ⟨t₀, ht₀, rfl⟩ | ⟨t₁, ht₁, rfl⟩
            · rcases Finset.mem_insert.mp hγ with rfl | hγ'
              · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA0 k⟩
              · rcases hdomT0 k t₀ ht₀ γ hγ' with ⟨s', hs', h1, h2, h3⟩
                exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
            · rcases Finset.mem_insert.mp hγ with rfl | hγ'
              · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA1 k⟩
              · rcases hdomT1 k t₁ ht₁ γ hγ' with ⟨s', hs', h1, h2, h3⟩
                exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
          · rcases htk with ⟨t₁, ht₁, rfl⟩ | ⟨t₀, ht₀, rfl⟩
            · rcases Finset.mem_insert.mp hγ with rfl | hγ'
              · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA0 k⟩
              · rcases hdomT1 k t₁ ht₁ γ hγ' with ⟨s', hs', h1, h2, h3⟩
                exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
            · rcases Finset.mem_insert.mp hγ with rfl | hγ'
              · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA1 k⟩
              · rcases hdomT0 k t₀ ht₀ γ hγ' with ⟨s', hs', h1, h2, h3⟩
                exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
        · intro uP
          let U1 := timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))
          let fEval : ℝ × Finset (SubCrossEntryIdx N Mf L Finset.univ) → ℝ := fun t =>
            t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP
          have hflat_sum :
              ∀ ks : List (Fin N),
                ((ks.flatMap mkPairList).map fEval).sum =
                  (ks.map (fun k => ((mkPairList k).map fEval).sum)).sum := by
            intro ks
            induction ks with
            | nil => simp
            | cons k ks' ihk =>
                simp [List.flatMap_cons, List.map_append, List.sum_append, ihk]
          have hmul_sum :
              ∀ (c : ℝ) (γh : SubCrossEntryIdx N Mf L Finset.univ)
                (ts : List (ℝ × Finset (SubCrossEntryIdx N Mf L Finset.univ))),
                (∀ t ∈ ts, γh ∉ t.2) →
                ((ts.map (fun t => (c * t.1, insert γh t.2))).map fEval).sum =
                  (c * subCrossEntryFn heven hMf2 γh uP) * (ts.map fEval).sum := by
            intro c γh ts hnm_ts
            induction ts with
            | nil => simp
            | cons t₀ ts' iht =>
                have hnm₀ : γh ∉ t₀.2 := hnm_ts t₀ List.mem_cons_self
                have hnm_rest : ∀ t ∈ ts', γh ∉ t.2 :=
                  fun t ht => hnm_ts t (List.mem_cons_of_mem t₀ ht)
                simp only [List.map_cons, List.sum_cons, iht hnm_rest]
                dsimp only [fEval]
                rw [Finset.prod_insert hnm₀]
                ring
          have hpair_eval : ∀ k : Fin N,
              ((mkPairList k).map fEval).sum =
                cPart p (((signedLinkEval_m47 U1 s).1 i₀ k) *
                  ((signedLinkProd_m47 U1 rest).1 k j₀)) := by
            intro k
            have hnm00 : ∀ t ∈ T0 k, γA0 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA0 k) (hpcA0 k) (hdomT0 k t ht)
            have hnm11 : ∀ t ∈ T1 k, γA1 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA1 k) (hpcA1 k) (hdomT1 k t ht)
            have hnm01 : ∀ t ∈ T1 k, γA0 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA0 k) (hpcA0 k) (hdomT1 k t ht)
            have hnm10 : ∀ t ∈ T0 k, γA1 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA1 k) (hpcA1 k) (hdomT0 k t ht)
            dsimp only [mkPairList]
            by_cases hp0 : p = 0
            · subst hp0
              simp only [↓reduceIte, List.map_append, List.sum_append]
              have hneg_eq :
                  (T1 k).map (fun t => (-(sgnA1 k * t.1), insert (γA1 k) t.2)) =
                    (T1 k).map (fun t => ((-sgnA1 k) * t.1, insert (γA1 k) t.2)) := by
                refine List.map_congr_left fun t _ => Prod.ext (by ring) rfl
              rw [hneg_eq,
                hmul_sum (sgnA0 k) (γA0 k) (T0 k) hnm00,
                hmul_sum (-sgnA1 k) (γA1 k) (T1 k) hnm11]
              have ha0 := hevalA0 k uP
              have ha1 := hevalA1 k uP
              have hb0 := hevalT0 k uP
              have hb1 := hevalT1 k uP
              dsimp only [U1, fEval] at ha0 ha1 hb0 hb1 ⊢
              rw [← hb0, ← hb1]
              have hneg_mul : (-sgnA1 k) * subCrossEntryFn heven hMf2 (γA1 k) uP =
                  -(sgnA1 k * subCrossEntryFn heven hMf2 (γA1 k) uP) := by ring
              rw [hneg_mul, ← ha0, ← ha1]
              simp only [cPart, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, Complex.mul_re]
              ring
            · have hp1 : p = 1 := by fin_cases p <;> tauto
              subst hp1
              simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte,
                List.map_append, List.sum_append,
                hmul_sum (sgnA0 k) (γA0 k) (T1 k) hnm01,
                hmul_sum (sgnA1 k) (γA1 k) (T0 k) hnm10]
              have ha0 := hevalA0 k uP
              have ha1 := hevalA1 k uP
              have hb0 := hevalT0 k uP
              have hb1 := hevalT1 k uP
              dsimp only [U1, fEval] at ha0 ha1 hb0 hb1 ⊢
              rw [← hb0, ← hb1, ← ha0, ← ha1]
              simp only [cPart, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, Complex.mul_im]
          dsimp only [allTerms]
          rw [hflat_sum]
          have hmap_congr :
              (List.finRange N).map (fun k => ((mkPairList k).map fEval).sum) =
                (List.finRange N).map (fun k =>
                  cPart p (((signedLinkEval_m47 U1 s).1 i₀ k) *
                    ((signedLinkProd_m47 U1 rest).1 k j₀))) :=
            List.map_congr_left fun k _ => hpair_eval k
          rw [hmap_congr, ← Fin.sum_univ_def]
          change cPart p (((signedLinkEval_m47 U1 s * signedLinkProd_m47 U1 rest).1) i₀ j₀) = _
          have hval : (signedLinkEval_m47 U1 s * signedLinkProd_m47 U1 rest).1 i₀ j₀ =
              ∑ k : Fin N, (signedLinkEval_m47 U1 s).1 i₀ k * (signedLinkProd_m47 U1 rest).1 k j₀ :=
            Matrix.mul_apply
          rw [hval]
          by_cases hp0 : p = 0
          · subst hp0; simp [cPart, Complex.re_sum]
          · have hp1 : p = 1 := by fin_cases p <;> tauto
            subst hp1; simp [cPart, Complex.im_sum]

private theorem restPair_one_add_m47 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) (β : ℝ)
    {g₁ g₂ : (LinkPosSub Mf L → SUN N) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    restPair heven hMf2 S β (fun _ => 1) (fun uP => g₁ uP + g₂ uP) =
      restPair heven hMf2 S β (fun _ => 1) g₁ + restPair heven hMf2 S β (fun _ => 1) g₂ := by
  let μP : Measure (LinkPosSub Mf L → SUN N) := Measure.pi fun _ => sunHaar N
  have hker := continuous_restKernel (N := N) heven hMf2 S β
  have hi₁ : Integrable (fun q : (LinkPosSub Mf L → SUN N) × (LinkPosSub Mf L → SUN N) =>
      restKernel heven hMf2 S β q.1 q.2 * (1 * g₁ q.1)) (μP.prod μP) :=
    (continuous_mul_fn_m47 hker
      (continuous_const_mul_fn_m47 1 (hg₁.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun q : (LinkPosSub Mf L → SUN N) × (LinkPosSub Mf L → SUN N) =>
      restKernel heven hMf2 S β q.1 q.2 * (1 * g₂ q.1)) (μP.prod μP) :=
    (continuous_mul_fn_m47 hker
      (continuous_const_mul_fn_m47 1 (hg₂.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold restPair
  have hpt :
      (fun q : (LinkPosSub Mf L → SUN N) × (LinkPosSub Mf L → SUN N) =>
        restKernel heven hMf2 S β q.1 q.2 * (1 * (g₁ q.1 + g₂ q.1))) =
      fun q =>
        restKernel heven hMf2 S β q.1 q.2 * (1 * g₁ q.1) +
          restKernel heven hMf2 S β q.1 q.2 * (1 * g₂ q.1) := by
    funext q; ring
  change (∫ q, restKernel heven hMf2 S β q.1 q.2 * (1 * (g₁ q.1 + g₂ q.1)) ∂(μP.prod μP)) /
      partitionFunction N L β =
    (∫ q, restKernel heven hMf2 S β q.1 q.2 * (1 * g₁ q.1) ∂(μP.prod μP)) /
      partitionFunction N L β +
    (∫ q, restKernel heven hMf2 S β q.1 q.2 * (1 * g₂ q.1) ∂(μP.prod μP)) /
      partitionFunction N L β
  rw [hpt, integral_add hi₁ hi₂, add_div]

private theorem restPair_one_const_mul_m47 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) (β c : ℝ)
    (g : (LinkPosSub Mf L → SUN N) → ℝ) :
    restPair heven hMf2 S β (fun _ => 1) (fun uP => c * g uP) =
      c * restPair heven hMf2 S β (fun _ => 1) g := by
  unfold restPair
  have hpt :
      (fun q : (LinkPosSub Mf L → SUN N) × (LinkPosSub Mf L → SUN N) =>
        restKernel heven hMf2 S β q.1 q.2 * (1 * (c * g q.1))) =
      fun q => c * (restKernel heven hMf2 S β q.1 q.2 * (1 * g q.1)) := by
    funext q; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

private theorem restPair_one_zero_m47 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) (β : ℝ) :
    restPair (N := N) heven hMf2 S β (fun _ => 1) (fun _ => 0) = 0 := by
  unfold restPair
  simp only [mul_zero, integral_zero, zero_div]

private theorem restPair_one_finset_sum_m47 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) (β : ℝ)
    {ι : Type*} (s : Finset ι) (g : ι → (LinkPosSub Mf L → SUN N) → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) :
    restPair heven hMf2 S β (fun _ => 1) (fun uP => ∑ i ∈ s, g i uP) =
      ∑ i ∈ s, restPair heven hMf2 S β (fun _ => 1) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact restPair_one_zero_m47 heven hMf2 S β
  | insert a s ha ih =>
      have ha_c : Continuous (g a) := hg a (Finset.mem_insert_self a s)
      have hs_c : Continuous (fun uP => ∑ i ∈ s, g i uP) :=
        continuous_finsetSum s fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hfn : (fun uP => ∑ i ∈ insert a s, g i uP) =
          fun uP => g a uP + ∑ i ∈ s, g i uP := by
        funext uP; exact Finset.sum_insert ha
      rw [hfn, restPair_one_add_m47 heven hMf2 S β ha_c hs_c,
        ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem restPair_one_monomial_list_eq_zero_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    [DecidableEq (SubCrossEntryIdx N Mf L Finset.univ)]
    (β : ℝ) {H : (LinkPosSub Mf L → SUN N) → ℝ} (hH : Continuous H)
    (hmon0 : ∀ J : Finset (SubCrossEntryIdx N Mf L Finset.univ),
      restPair heven hMf2 Finset.univ β (fun _ => 1)
        (fun uP => (∏ γ ∈ J, subCrossEntryFn heven hMf2 γ uP) * H uP) = 0)
    (terms : List (ℝ × Finset (SubCrossEntryIdx N Mf L Finset.univ))) :
    Continuous (fun uP =>
      (terms.map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum * H uP) ∧
    restPair heven hMf2 Finset.univ β (fun _ => 1)
      (fun uP =>
        (terms.map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum * H uP) = 0 := by
  induction terms with
  | nil =>
      simp only [List.map_nil, List.sum_nil, zero_mul]
      exact ⟨continuous_const, restPair_one_zero_m47 heven hMf2 Finset.univ β⟩
  | cons t₀ rest ih =>
      rcases ih with ⟨hc_rest, hz_rest⟩
      let m₀ : (LinkPosSub Mf L → SUN N) → ℝ := fun uP =>
        (∏ γ ∈ t₀.2, subCrossEntryFn heven hMf2 γ uP) * H uP
      have hm₀_c : Continuous m₀ :=
        continuous_mul_fn_m47
          (continuous_finsetProd _ fun γ _ => continuous_subCrossEntryFn (N := N) heven hMf2 γ)
          hH
      have hfn :
          (fun uP =>
            (((t₀ :: rest).map
              (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum) * H uP) =
          fun uP =>
            t₀.1 * m₀ uP +
              ((rest.map
                (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum) * H uP := by
        funext uP
        simp only [List.map_cons, List.sum_cons]
        dsimp only [m₀]; ring
      rw [hfn]
      refine ⟨continuous_add_fn_m47 (continuous_const_mul_fn_m47 t₀.1 hm₀_c) hc_rest, ?_⟩
      rw [restPair_one_add_m47 heven hMf2 Finset.univ β
          (continuous_const_mul_fn_m47 t₀.1 hm₀_c) hc_rest,
        restPair_one_const_mul_m47 heven hMf2 Finset.univ β t₀.1 m₀,
        hmon0 t₀.2, hz_rest]
      ring

private theorem restPair_one_planarRect_mul_H_eq_zero_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    [DecidableEq (SubCrossEntryIdx N Mf L Finset.univ)]
    (β : ℝ) {H : (LinkPosSub Mf L → SUN N) → ℝ} (hH : Continuous H)
    (hmon0 : ∀ J : Finset (SubCrossEntryIdx N Mf L Finset.univ),
      restPair heven hMf2 Finset.univ β (fun _ => 1)
        (fun uP => (∏ γ ∈ J, subCrossEntryFn heven hMf2 γ uP) * H uP) = 0)
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hμν : μ ≠ ν)
    {R T : ℕ} (hR1 : 1 ≤ R) (hRL : R < L μ) (hT1 : 1 ≤ T) (hTL : T < L ν) :
    restPair heven hMf2 Finset.univ β (fun _ => 1)
      (fun uP =>
        planarRectWilsonLoopRe x₀ μ ν R T
          (timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))) * H uP) = 0 := by
  let l := rectBoundaryList_m47 x₀ μ ν R T
  have hl_ne : l ≠ [] := rectBoundaryList_ne_nil_m47 x₀ μ ν hR1
  have hl_nd : (l.map Prod.fst).Nodup :=
    nodup_map_fst_rectBoundaryList_m47 x₀ hμν hR1 hRL hT1 hTL
  have hl_zs := rectBoundaryList_mem_zeroSlice_m47 hx0 hμ0 hν0 R T
  choose diagTerms _ hdiagEval using fun i : Fin N =>
    signedLinkProd_entry_monomial_expansion_univ_m47 (N := N) heven hMf2 l hl_ne hl_nd hl_zs i i 0
  let diagFn : Fin N → (LinkPosSub Mf L → SUN N) → ℝ := fun i uP =>
    ((diagTerms i).map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum * H uP
  have hdiag : ∀ i : Fin N,
      Continuous (diagFn i) ∧
      restPair heven hMf2 Finset.univ β (fun _ => 1) (diagFn i) = 0 := fun i =>
    restPair_one_monomial_list_eq_zero_m47 heven hMf2 β hH hmon0 (diagTerms i)
  have hW_eq :
      (fun uP =>
        planarRectWilsonLoopRe x₀ μ ν R T
          (timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))) * H uP) =
      fun uP => (1 / (N : ℝ)) * ∑ i : Fin N, diagFn i uP := by
    funext uP
    dsimp only [diagFn]
    unfold planarRectWilsonLoopRe
    rw [← signedLinkProd_rectBoundaryList_m47
      (timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))) x₀ μ ν R T]
    have htr_re :
        (signedLinkProd_m47
          (timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))) l).1.trace.re =
        ∑ i : Fin N,
          ((diagTerms i).map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum := by
      unfold Matrix.trace Matrix.diag
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := hdiagEval i uP
      simpa [cPart] using h
    rw [htr_re, div_mul_eq_mul_div, ← Finset.sum_mul]
    ring
  rw [hW_eq, restPair_one_const_mul_m47,
    restPair_one_finset_sum_m47 heven hMf2 Finset.univ β Finset.univ diagFn
      (fun i _ => (hdiag i).1),
    Finset.sum_eq_zero (fun i _ => (hdiag i).2), mul_zero]

private theorem coarseZeroMomentum_fineCorrelator_one_pos_m47
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {β : ℝ} (hβ : 2 ≤ β) :
    let Lk := rgScaleLattice k M
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
    0 < sliceConnectedCorrelator N Lk β F_zm 1 := by
  classical
  intro Lk O_zm F_zm
  have hN1 : 1 ≤ N := by omega
  have hβ_nn : 0 ≤ β := by linarith
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  let Mfine := 2 ^ k * M₀
  have hMf2 : 2 ≤ Mfine := by dsimp only [Mfine]; nlinarith
  have heven : Lk 0 = 2 * Mfine := by
    dsimp only [Lk, Mfine]; rw [rgScaleLattice_eq_pow_mul_m47 k M 0, heven_M0]; ring
  have h2k_lt : ∀ α : Fin 4, 2 ^ k < Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m47 k M α]; have := hM2 α; nlinarith
  rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
    ⟨hO_zs, hO_gauge, hO_cont⟩
  have hF_zs : IsZeroSliceSpatialObservable F_zm :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 hO_zs
  have hF_cont : Continuous F_zm :=
    hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.1
  have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F_zm (gaugeTransform Γ U) = F_zm U := by
    intro Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F_zm, O_zm, Function.comp_apply]
    rw [hγ, hO_gauge γ_c]
  have hC0_pos : 0 < sliceConnectedCorrelator N Lk β F_zm 0 :=
    (coarseZeroMomentum_nonconstant_and_correlator_zero_pos_m47 hN k hM2).2.2 β
  have hC1_nn : 0 ≤ sliceConnectedCorrelator N Lk β F_zm 1 :=
    sliceConnectedCorrelator_nonneg_all_times heven hMf2 hβ_nn hF_zs hF_gauge hF_cont 1
  by_contra hnot_pos
  have hC1_zero : sliceConnectedCorrelator N Lk β F_zm 1 = 0 := by linarith
  let S : Finset (CrossingPlaqSub Mfine Lk) := Finset.univ
  let U1Of : (LinkPosSub Mfine Lk → SUN N) → GaugeConfig N Lk := fun uP =>
    timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))
  have hU1_cont : Continuous U1Of :=
    (continuous_timeShiftConfig 1).comp (continuous_pairLinkCfg_one heven hMf2)
  set μF : ℝ := wilsonExpectation N Lk β F_zm
  let H : (LinkPosSub Mfine Lk → SUN N) → ℝ := fun uP => F_zm (U1Of uP) - μF
  have hH_cont : Continuous H := continuous_sub_fn_m47 (hF_cont.comp hU1_cont) continuous_const
  have hmon0 : ∀ J : Finset (SubCrossEntryIdx N Mfine Lk S),
      restPair heven hMf2 S β (fun _ => 1)
        (fun uP => (∏ γ ∈ J, subCrossEntryFn heven hMf2 γ uP) * H uP) = 0 := by
    intro J
    have hb := restPair_one_monomial_sq_le_bochner hN1 heven hMf2 S hβ hF_zs hF_gauge hF_cont J
    dsimp only at hb
    rw [hC1_zero, mul_zero] at hb
    exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
  have h1H_zero : restPair heven hMf2 S β (fun _ => 1) H = 0 := by
    have h0 := hmon0 ∅
    simpa only [Finset.prod_empty, one_mul] using h0
  have hx0_zero : ∀ z : CoarseSpatial3D_m47 M,
      embedRGScaleSite k (embedZeroSliceSite z) 0 = 0 := by
    intro z
    apply ZMod.val_injective
    rw [embedRGScaleSite_val_m47]
    have hz0 : embedZeroSliceSite z 0 = 0 := rfl
    rw [hz0, ZMod.val_zero, mul_zero, ZMod.val_zero]
  let g12 : CoarseSpatial3D_m47 M → (LinkPosSub Mfine Lk → SUN N) → ℝ := fun z uP =>
    planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 2 (2 ^ k) (2 ^ k)
      (U1Of uP) * H uP
  let g13 : CoarseSpatial3D_m47 M → (LinkPosSub Mfine Lk → SUN N) → ℝ := fun z uP =>
    planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 1 3 (2 ^ k) (2 ^ k)
      (U1Of uP) * H uP
  let g23 : CoarseSpatial3D_m47 M → (LinkPosSub Mfine Lk → SUN N) → ℝ := fun z uP =>
    planarRectWilsonLoopRe (embedRGScaleSite k (embedZeroSliceSite z)) 2 3 (2 ^ k) (2 ^ k)
      (U1Of uP) * H uP
  have hg12_c : ∀ z, Continuous (g12 z) := fun z =>
    continuous_mul_fn_m47
      ((continuous_planarRectWilsonLoopRe _ 1 2 (2 ^ k) (2 ^ k)).comp hU1_cont) hH_cont
  have hg13_c : ∀ z, Continuous (g13 z) := fun z =>
    continuous_mul_fn_m47
      ((continuous_planarRectWilsonLoopRe _ 1 3 (2 ^ k) (2 ^ k)).comp hU1_cont) hH_cont
  have hg23_c : ∀ z, Continuous (g23 z) := fun z =>
    continuous_mul_fn_m47
      ((continuous_planarRectWilsonLoopRe _ 2 3 (2 ^ k) (2 ^ k)).comp hU1_cont) hH_cont
  have hg12_z : ∀ z, restPair heven hMf2 S β (fun _ => 1) (g12 z) = 0 := fun z =>
    restPair_one_planarRect_mul_H_eq_zero_m47 heven hMf2 β hH_cont hmon0
      _ (hx0_zero z) (by decide) (by decide) (by decide)
      hpow1 (h2k_lt 1) hpow1 (h2k_lt 2)
  have hg13_z : ∀ z, restPair heven hMf2 S β (fun _ => 1) (g13 z) = 0 := fun z =>
    restPair_one_planarRect_mul_H_eq_zero_m47 heven hMf2 β hH_cont hmon0
      _ (hx0_zero z) (by decide) (by decide) (by decide)
      hpow1 (h2k_lt 1) hpow1 (h2k_lt 3)
  have hg23_z : ∀ z, restPair heven hMf2 S β (fun _ => 1) (g23 z) = 0 := fun z =>
    restPair_one_planarRect_mul_H_eq_zero_m47 heven hMf2 β hH_cont hmon0
      _ (hx0_zero z) (by decide) (by decide) (by decide)
      hpow1 (h2k_lt 2) hpow1 (h2k_lt 3)
  have hF1H_eq :
      (fun uP => F_zm (U1Of uP) * H uP) =
        fun uP =>
          (1 / (3 * Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ))) *
            ((∑ z : CoarseSpatial3D_m47 M, g12 z uP) +
              (∑ z : CoarseSpatial3D_m47 M, g13 z uP) +
              (∑ z : CoarseSpatial3D_m47 M, g23 z uP)) := by
    funext uP
    dsimp only [F_zm, O_zm, g12, g13, g23, Function.comp_apply]
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_m47 (pureRGDecimate k (U1Of uP))]
    simp_rw [zeroSliceCubic_pureRGDecimate_eq_three_planes_m47 k _ (U1Of uP)]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hF1H_zero : restPair heven hMf2 S β (fun _ => 1) (fun uP => F_zm (U1Of uP) * H uP) = 0 := by
    have hc12 : Continuous (fun uP => ∑ z : CoarseSpatial3D_m47 M, g12 z uP) :=
      continuous_finsetSum _ fun z _ => hg12_c z
    have hc13 : Continuous (fun uP => ∑ z : CoarseSpatial3D_m47 M, g13 z uP) :=
      continuous_finsetSum _ fun z _ => hg13_c z
    have hc23 : Continuous (fun uP => ∑ z : CoarseSpatial3D_m47 M, g23 z uP) :=
      continuous_finsetSum _ fun z _ => hg23_c z
    rw [hF1H_eq, restPair_one_const_mul_m47,
      restPair_one_add_m47 heven hMf2 S β (continuous_add_fn_m47 hc12 hc13) hc23,
      restPair_one_add_m47 heven hMf2 S β hc12 hc13,
      restPair_one_finset_sum_m47 heven hMf2 S β Finset.univ g12 (fun z _ => hg12_c z),
      restPair_one_finset_sum_m47 heven hMf2 S β Finset.univ g13 (fun z _ => hg13_c z),
      restPair_one_finset_sum_m47 heven hMf2 S β Finset.univ g23 (fun z _ => hg23_c z),
      Finset.sum_eq_zero (fun z _ => hg12_z z),
      Finset.sum_eq_zero (fun z _ => hg13_z z),
      Finset.sum_eq_zero (fun z _ => hg23_z z)]
    ring
  have hH2_zero : restPair heven hMf2 S β (fun _ => 1) (fun uP => (H uP) ^ 2) = 0 := by
    have hpt : (fun uP => (H uP) ^ 2) = fun uP => F_zm (U1Of uP) * H uP + (-μF) * H uP := by
      funext uP; dsimp only [H]; ring
    have hc_FU1 : Continuous (fun uP => F_zm (U1Of uP)) := hF_cont.comp hU1_cont
    rw [hpt,
      restPair_one_add_m47 heven hMf2 S β
        (g₁ := fun uP => F_zm (U1Of uP) * H uP)
        (g₂ := fun uP => (-μF) * H uP)
        (continuous_mul_fn_m47 hc_FU1 hH_cont)
        (continuous_const_mul_fn_m47 (-μF) hH_cont),
      restPair_one_const_mul_m47 heven hMf2 S β (-μF) H,
      hF1H_zero, h1H_zero]
    ring
  have hloc := correlator_zero_and_one_localized_bounds hN1 heven hMf2 S hβ_nn
    hF_zs hF_gauge hF_cont
  dsimp only at hloc
  have hC0_le0 : sliceConnectedCorrelator N Lk β F_zm 0 ≤ 0 := by
    calc sliceConnectedCorrelator N Lk β F_zm 0
        ≤ restPair heven hMf2 S β (fun _ => 1) (fun uP => (H uP) ^ 2) := hloc.1
      _ = 0 := hH2_zero
  linarith

private theorem sliceConnectedCorrelator_allTime_pos_of_zero_one_pos_m47
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {Mf : ℕ}
    (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf) {β : ℝ} (hβ : 0 ≤ β)
    {F : GaugeConfig N L → ℝ}
    (hF_zs : IsZeroSliceSpatialObservable F)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U)
    (hF_cont : Continuous F)
    (hC0 : 0 < sliceConnectedCorrelator N L β F 0)
    (hC1 : 0 < sliceConnectedCorrelator N L β F 1) :
    ∀ t : ℕ, 0 < sliceConnectedCorrelator N L β F t := by
  have hhalf : ∀ {s : ℕ}, s ≤ Mf → 0 < sliceConnectedCorrelator N L β F s := by
    intro s hs
    have hpow := sliceConnectedCorrelator_ge_pow_unit_ratio heven hMf2 hβ
      hF_zs hF_gauge hF_cont hs
    exact lt_of_lt_of_le (mul_pos hC0 (pow_pos (div_pos hC1 hC0) s)) hpow
  intro t
  have hmod : sliceConnectedCorrelator N L β F t =
      sliceConnectedCorrelator N L β F (t % L 0) := by
    unfold sliceConnectedCorrelator
    simp_rw [ZMod.natCast_mod]
  rw [hmod]
  set r := t % L 0
  have hr_lt : r < 2 * Mf := by
    rw [← heven]
    exact Nat.mod_lt t (by omega)
  by_cases hrM : r ≤ Mf
  · exact hhalf hrM
  · rw [← sliceConnectedCorrelator_reflect_period heven β hF_zs (by omega : r ≤ 2 * Mf)]
    exact hhalf (by omega : 2 * Mf - r ≤ Mf)

/-- **Flagship Theorem 3 (All-Scale `∀ k : ℕ` Weak-Coupling `2 ≤ β` All-Time `∀ τ : ℕ` Strict
Positivity, Unconditional OS Step-Ratio Hierarchy, and Strict Finite-Volume Coarse Glueball
Effective Mass of the Coarse Zero-Momentum `0⁺⁺` Glueball Correlator)**:
1. **All-Scale (`∀ k : ℕ`), All-Coupling (`∀ β : ℝ`) Non-Constancy & Equal-Time Variance
   Positivity**:
   For every `2 ≤ N`, `k : ℕ`, and `∀ α : Fin 4, 2 ≤ M α`, `sliceZeroMomentumOctahedralClover 0`
   on `GaugeConfig N M` and its `k`-scale decimation pullback `O_zm ∘ pureRGDecimate k` on
   `GaugeConfig N (rgScaleLattice k M)` are strictly non-constant, and
   `0 < sliceConnectedCorrelator N (rgScaleLattice k M) β (O_zm ∘ pureRGDecimate k) 0` across **all**
   `β : ℝ` (hence `0 < weightedVariance wk O_zm` for `0 ≤ β`, `M 0 = 2 * M₀`, `2 ≤ M₀`).
2. **All-Scale (`∀ k : ℕ`), Weak-Coupling (`2 ≤ β`), All-Time (`∀ t, τ : ℕ`) Strict Correlator
   Positivity & Unconditional Coarse OS Step-Ratio Hierarchy**:
   On every even-time coarse torus `M` (`M 0 = 2 * M₀`, `2 ≤ M₀`, `∀ α, 2 ≤ M α`) at `2 ≤ β` and
   `2 ≤ N`, for every scale depth `k : ℕ`:
   - `0 < sliceConnectedCorrelator N (rgScaleLattice k M) β (O_zm ∘ pureRGDecimate k) t` for **all**
     fine integer times `t : ℕ`, and `0 < weightedConnectedCorrelator wk O_zm τ` for **all** coarse
     integer times `τ : ℕ`;
   - Unconditional coarse midpoint turnaround
     `1 ≤ weightedConnectedCorrelator wk O_zm (M₀ + 1) / weightedConnectedCorrelator wk O_zm M₀`
     and unconditional strict consecutive coarse step-ratio monotonicity
     `0 < C_c 1 / C_c 0 ≤ C_c (τ₁ + 1) / C_c τ₁ ≤ C_c (τ₂ + 1) / C_c τ₂ ≤ 1` for all
     `τ₁ ≤ τ₂ < M₀`.
3. **Constructive Strict Two-Sided Coarse Step-Ratio Sandwich `0 < C_c 1 / C_c 0 < 1` & Strict
   Coarse Effective-RG `0⁺⁺` Glueball Mass Positivity**:
   For `2 ≤ N`, `k : ℕ`, `M α = 2 * M_half α` (`2 ≤ M_half α`),
   `constructiveMultiscaleThreshold N k ≤ β`, and `∀ i : Fin 3, Real.log β ≤ rgScaleLattice k M i.succ`,
   `0 < weightedConnectedCorrelator wk O_zm 1 / weightedConnectedCorrelator wk O_zm 0 < 1` and
   `0 < -Real.log (weightedConnectedCorrelator wk O_zm 1 / weightedConnectedCorrelator wk O_zm 0)`. -/
theorem coarseZeroMomentumGlueball_allScale_weakCoupling_allTime_positivity_and_hierarchy
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, 2 ≤ M α) →
        let Lk := rgScaleLattice k M
        let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
        let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
        (∃ V₁ V₂ : GaugeConfig N M, O_zm V₁ ≠ O_zm V₂) ∧
        (∃ U₁ U₂ : GaugeConfig N Lk, F_zm U₁ ≠ F_zm U₂) ∧
        ∀ β : ℝ, 0 < sliceConnectedCorrelator N Lk β F_zm 0) ∧
    (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
      M 0 = 2 * M₀ → 2 ≤ M₀ → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {β : ℝ}, 2 ≤ β →
        let Lk := rgScaleLattice k M
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
        let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
        let F_zm : GaugeConfig N Lk → ℝ := O_zm ∘ pureRGDecimate k
        let C_c := weightedConnectedCorrelator wk O_zm
        0 < weightedVariance wk O_zm ∧
        (∀ t : ℕ, 0 < sliceConnectedCorrelator N Lk β F_zm t) ∧
        (∀ τ : ℕ, 0 < C_c τ) ∧
        1 ≤ C_c (M₀ + 1) / C_c M₀ ∧
        ∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ < M₀ →
          0 < C_c 1 / C_c 0 ∧
          C_c 1 / C_c 0 ≤ C_c (τ₁ + 1) / C_c τ₁ ∧
          C_c (τ₁ + 1) / C_c τ₁ ≤ C_c (τ₂ + 1) / C_c τ₂ ∧
          C_c (τ₂ + 1) / C_c τ₂ ≤ 1) ∧
    (∀ (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, M α = 2 * M_half α) →
      (∀ α : Fin 4, 2 ≤ M_half α) →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
        let Lk := rgScaleLattice k M
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
        let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
        let C_c := weightedConnectedCorrelator wk O_zm
        0 < C_c 1 / C_c 0 ∧
        C_c 1 / C_c 0 < 1 ∧
        0 < -Real.log (C_c 1 / C_c 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k M _ hM2
    exact coarseZeroMomentum_nonconstant_and_correlator_zero_pos_m47 hN k hM2
  · intro k M _ M₀ heven_M0 hM₀ hM2 β hβ2 Lk wk O_zm F_zm C_c
    have hβ0 : 0 ≤ β := by linarith
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    let Mfine := 2 ^ k * M₀
    have hMf2 : 2 ≤ Mfine := by dsimp only [Mfine]; nlinarith
    have heven_Lk0 : Lk 0 = 2 * Mfine := by
      dsimp only [Lk, Mfine]; rw [rgScaleLattice_eq_pow_mul_m47 k M 0, heven_M0]; ring
    rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
      ⟨hO_zs, hO_gauge, hO_cont⟩
    have hm45_2 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k heven_M0 hM₀ hβ0 hO_zs hO_gauge hO_cont
    have hF_zs : IsZeroSliceSpatialObservable F_zm :=
      ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).1 k).1 hO_zs
    have hF_cont : Continuous F_zm :=
      hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)).1.2.1
    have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
        F_zm (gaugeTransform Γ U) = F_zm U := by
      intro Γ U
      rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
      dsimp only [F_zm, O_zm, Function.comp_apply]
      rw [hγ, hO_gauge γ_c]
    have hC0 : 0 < sliceConnectedCorrelator N Lk β F_zm 0 :=
      (coarseZeroMomentum_nonconstant_and_correlator_zero_pos_m47 hN k hM2).2.2 β
    have hC1 : 0 < sliceConnectedCorrelator N Lk β F_zm 1 :=
      coarseZeroMomentum_fineCorrelator_one_pos_m47 hN k heven_M0 hM₀ hM2 hβ2
    have hall_fine : ∀ t : ℕ, 0 < sliceConnectedCorrelator N Lk β F_zm t :=
      sliceConnectedCorrelator_allTime_pos_of_zero_one_pos_m47 heven_Lk0 hMf2 hβ0
        hF_zs hF_gauge hF_cont hC0 hC1
    have hall_coarse : ∀ τ : ℕ, 0 < C_c τ := by
      intro τ
      dsimp only [C_c]
      rw [hm45_2.1.2.2 τ]
      exact hall_fine (2 ^ k * τ)
    have hvar_pos : 0 < weightedVariance wk O_zm := by
      have hvar_eq : weightedVariance wk O_zm = C_c 0 := by
        dsimp only [C_c]
        rw [hm45_2.1.2.1, hm45_2.1.2.2 0, mul_zero]
        unfold sliceConnectedCorrelator wilsonVariance
        simp_rw [Nat.cast_zero, timeShiftConfig_zero, sq]
      rw [hvar_eq]
      exact hall_coarse 0
    have hturn : 1 ≤ C_c (M₀ + 1) / C_c M₀ :=
      hm45_2.2.2.2.2.2.1 (hall_coarse M₀)
    refine ⟨hvar_pos, hall_fine, hall_coarse, hturn, fun {τ₁ τ₂} h12 h2M => ?_⟩
    rcases hm45_2.2.2.2.2.2.2 h12 h2M (hall_coarse (τ₂ + 1)) with
      ⟨_, _, _, _, hr1, hr2, hr3⟩
    exact ⟨div_pos (hall_coarse 1) (hall_coarse 0), hr1, hr2, hr3⟩
  · intro k M M_half _ heven_M hMh2 β hβ_thr hlogLs Lk wk O_zm C_c
    have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven_M α; have := hMh2 α; omega
    have hβ2 : (2 : ℝ) ≤ β :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ_thr)
    have hβ_pos : 0 < β := by linarith
    have hC0 : 0 < C_c 0 := by
      have hall : ∀ τ : ℕ, 0 < C_c τ := by
        intro τ
        dsimp only [C_c]
        rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
          ⟨hO_zs, hO_gauge, hO_cont⟩
        have hm45_2 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
          (N := N) (M := M)).2.1 k (heven_M 0) (hMh2 0) (le_of_lt hβ_pos) hO_zs hO_gauge hO_cont
        rw [hm45_2.1.2.2 τ]
        have hMf2 : 2 ≤ 2 ^ k * M_half 0 := by
          have := Nat.one_le_pow k 2 (by decide); have := hMh2 0; nlinarith
        have heven_Lk0 : Lk 0 = 2 * (2 ^ k * M_half 0) := by
          dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m47 k M 0, heven_M 0]; ring
        have hF_zs := ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
          (N := N) (M := M)).1 k).1 hO_zs
        have hF_cont := hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
          (N := N) k (M := M)).1.2.1
        have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
            (O_zm ∘ pureRGDecimate k) (gaugeTransform Γ U) = (O_zm ∘ pureRGDecimate k) U := by
          intro Γ U
          rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
            (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
          dsimp only [O_zm, Function.comp_apply]; rw [hγ, hO_gauge γ_c]
        exact sliceConnectedCorrelator_allTime_pos_of_zero_one_pos_m47 heven_Lk0 hMf2
          (le_of_lt hβ_pos) hF_zs hF_gauge hF_cont
          ((coarseZeroMomentum_nonconstant_and_correlator_zero_pos_m47 hN k hM2).2.2 β)
          (coarseZeroMomentum_fineCorrelator_one_pos_m47 hN k (heven_M 0) (hMh2 0) hM2 hβ2)
          (2 ^ k * τ)
      exact hall 0
    have hC1 : 0 < C_c 1 := by
      rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_m47 (N := N) (L := M) with
        ⟨hO_zs, hO_gauge, hO_cont⟩
      have hm45_2 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).2.1 k (heven_M 0) (hMh2 0) (le_of_lt hβ_pos) hO_zs hO_gauge hO_cont
      dsimp only [C_c]
      rw [hm45_2.1.2.2 1]
      have hMf2 : 2 ≤ 2 ^ k * M_half 0 := by
        have := Nat.one_le_pow k 2 (by decide); have := hMh2 0; nlinarith
      have heven_Lk0 : Lk 0 = 2 * (2 ^ k * M_half 0) := by
        dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m47 k M 0, heven_M 0]; ring
      have hF_zs := ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).1 k).1 hO_zs
      have hF_cont := hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)).1.2.1
      have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
          (O_zm ∘ pureRGDecimate k) (gaugeTransform Γ U) = (O_zm ∘ pureRGDecimate k) U := by
        intro Γ U
        rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
          (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
        dsimp only [O_zm, Function.comp_apply]; rw [hγ, hO_gauge γ_c]
      exact sliceConnectedCorrelator_allTime_pos_of_zero_one_pos_m47 heven_Lk0 hMf2
        (le_of_lt hβ_pos) hF_zs hF_gauge hF_cont
        ((coarseZeroMomentum_nonconstant_and_correlator_zero_pos_m47 hN k hM2).2.2 β)
        (coarseZeroMomentum_fineCorrelator_one_pos_m47 hN k (heven_M 0) (hMh2 0) hM2 hβ2)
        (2 ^ k * 1)
    have hdrop1 := (coarseZeroMomentum_fluct_and_drop_ge_m47 hN k heven_M hMh2 hβ_thr hlogLs).2.2
      (τ := 1) le_rfl (by have := heven_M 0; have := hMh2 0; omega)
    have hdrop_pos : 0 < ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN21 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    have hC1_lt_C0 : C_c 1 < C_c 0 := by
      dsimp only [C_c] at *
      linarith
    have hrat_pos : 0 < C_c 1 / C_c 0 := div_pos hC1 hC0
    have hrat_lt1 : C_c 1 / C_c 0 < 1 := (div_lt_one hC0).mpr hC1_lt_C0
    refine ⟨hrat_pos, hrat_lt1, ?_⟩
    have hlog_neg : Real.log (C_c 1 / C_c 0) < 0 := Real.log_neg hrat_pos hrat_lt1
    linarith

end TruthMines.YangMills4DMassGap
