module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TruthMines.YangMills4DMassGap.JointPatchShellDetectabilityAndBoxFlowContinuumBridge
public import TruthMines.YangMills4DMassGap.PlaquetteIncidence
public import TruthMines.YangMills4DMassGap.SUNCasimir

/-!
# Multi-Step Open-Box `SU(N)` Lie-Exponential Wilson Flow, Exact Steepest-Descent Identity, Continuous Smoothed Marginal-Rank Witness (`Var_β ≤ 1`), and Concrete Two-Scale Continuum OS Mass-Gap Bridge

Constructs and machine-checks the concrete four-dimensional `SU(N)` open-box Wilson-flow observable
and its manifestly continuous, mean-zero, unit-variance-bounded marginal-rank witness on
`GaugeConfig N L`, discharging both `IsMultiTimePosWindowObservable (2 * m)` and
`wilsonVariance ≤ 1` unconditionally in the renormalization-free (`Z ≡ 1`) two-scale continuum
Osterwalder–Schrader mass-gap bridge:

1. **Exact `𝔰𝔲(N)` Traceless Hermitian Force Projection & Unitary Conjugation Equivariance of
   `sunExp`** (`suHermImagPart`, `suForceProj`, `suForceProj_isHermitian`,
   `suForceProj_trace_eq_zero`, `suForceProj_conj_sun`, `sunExp_conj_sun`,
   `continuous_suForceProj`, `continuous_sunExp_of_continuous`):
   - Projects any complex `N × N` matrix `M` onto `suForceProj M = H - (Tr(H) / N) I_N` where
     `H = (-i / 2) (M - Mᴴ)`, proving Hermiticity, exact tracelessness (`1 ≤ N`), continuity,
     `SU(N)` adjoint conjugation equivariance, and exact `SU(N)` group-exponential conjugation
     `sunExp (g M g⁻¹) (-t) = g · sunExp M (-t) · g⁻¹`.

2. **Multi-Step Open-Box 4D `SU(N)` Lie-Exponential Wilson Flow, Exact Action Steepest Descent, and
   All-Step OS Positive-Window Locality** (`boxRootedHolonomySum`, `openBoxLieFlowStep`,
   `openBoxLieFlow`, `continuous_openBoxLieFlow`, `openBoxLieFlow_gaugeTransform`,
   `openBoxLieFlow_congr_of_window`, `hasDerivAt_boxWilsonAction_singleLink_flow_zero`,
   `openBoxFlowPlaquetteDefect`, `isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect`):
   - Defines multi-step Lie-group exponential Wilson flow `openBoxLieFlow hN B_int B_plaq dt S` on
     any open positive-time subvolume `(B_int, B_plaq)` contained in `IsClosedPosHalfLink r`
     (including concrete `posWindowSubboxPlaquettes r P_site` on `t ∈ [0, 2 m]`);
   - Proves that updating link `e₀` along `t ↦ singleLinkMultiplier e₀ (sunExp B (-t)) * U` has
     exact initial derivative `-(1 / N) ∑_{i, j} ‖(suForceProj M)_{i j}‖² ≤ 0` on the
     box-restricted Wilson action `∑_{p ∈ B_plaq} (1 - Re Tr(U_p) / N)`;
   - Proves by induction for **every** flow step count `S : ℕ` and step size `dt : ℝ` that
     `openBoxFlowPlaquetteDefect` takes values in `[0, 2]` and satisfies
     `IsMultiTimePosWindowObservable r`, preserving exact 4D Osterwalder–Schrader reflection
     positivity across arbitrary multi-step 4D open-box Wilson flow (in contrast to un-boxed 4D
     Wilson flow).

3. **Continuous Smoothed Antisymmetric Marginal-Rank Witness `F_ε`, `S₃`-Symmetrized Universal
   Variance Bound `Var_β(F_ε) ≤ 1`, and Concrete Two-Scale Continuum Bridge**
   (`smoothRankKernel`, `smoothRankKernel_cyclic_triple_le_one`, `smoothedMarginalRankWitness`,
   `wilsonExpectation_smoothedMarginalRankWitness_eq_zero`,
   `isMultiTimePosWindowObservable_smoothedMarginalRankWitness`,
   `wilsonVariance_smoothedMarginalRankWitness_le_one`,
   `exists_continuum_osQuotient_twoSidedMassGap_of_openBoxFlow_smoothedRank`):
   - Resolves the discontinuity / atom-freeness obstruction of indicator empirical CDFs on compact
     `GaugeConfig N L` by introducing `F_ε(U) = √3 · 𝔼_{U' ∼ μ_β}[clamp((Y(U) - Y(U')) / ε)]`
     (`ε > 0`), proving `(√3 / ε)`-Lipschitz continuity, exact mean zero `𝔼_β[F_ε] = 0`,
     inheritance of `IsMultiTimePosWindowObservable r`, and the **universal distribution-free
     `S₃`-symmetrized variance bound `Var_β(F_ε) ≤ 1`** via the pointwise triple cyclic inequality
     `K(x₁ - x₂) K(x₁ - x₃) + K(x₂ - x₁) K(x₂ - x₃) + K(x₃ - x₁) K(x₃ - x₂) ≤ 1`;
   - Connects concrete `S_k`-step open-box Lie-exponential Wilson-flow rank witnesses directly to
     `exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness`
     with zero auxiliary variance or OS-window hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Exact `𝔰𝔲(N)` Traceless Hermitian Force Projection & `SU(N)` Exponential
Conjugation -/

/-- Hermitian imaginary-part projection `H(M) = (-i / 2) (M - Mᴴ)`. -/
noncomputable def suHermImagPart {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (-Complex.I / 2 : ℂ) • (M - Mᴴ)

/-- Traceless Hermitian `𝔰𝔲(N)` force projection `B(M) = H(M) - (Tr(H(M)) / N) I_N`. -/
noncomputable def suForceProj {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let H := suHermImagPart M
  H - (H.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

theorem suHermImagPart_isHermitian {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (suHermImagPart M).IsHermitian := by
  ext i j
  simp only [suHermImagPart, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, star_mul', star_div₀, star_neg, star_sub, Complex.star_def,
    Complex.conj_I, Complex.conj_conj, map_ofNat]
  ring

private theorem star_trace_of_isHermitian {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) : star H.trace = H.trace := by
  have h1 : star H.trace = (Hᴴ).trace := by
    unfold Matrix.trace Matrix.diag
    simp only [Complex.star_def, map_sum, Matrix.conjTranspose_apply]
  rw [h1, hH.eq]

theorem suForceProj_isHermitian {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (suForceProj M).IsHermitian := by
  have hH := suHermImagPart_isHermitian M
  have htr : star (suHermImagPart M).trace = (suHermImagPart M).trace :=
    star_trace_of_isHermitian hH
  rw [Matrix.IsHermitian, suForceProj, Matrix.conjTranspose_sub, hH.eq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  have hsc : star ((suHermImagPart M).trace / (N : ℂ)) =
      (suHermImagPart M).trace / (N : ℂ) := by
    rw [star_div₀, htr, star_natCast]
  rw [hsc]

theorem suForceProj_trace_eq_zero {N : ℕ} (hN : 1 ≤ N) (M : Matrix (Fin N) (Fin N) ℂ) :
    (suForceProj M).trace = 0 := by
  unfold suForceProj
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_cancel₀ _ hNc, sub_self]

private theorem sun_inv_val_eq_conjTranspose {N : ℕ} (g : SUN N) :
    (g⁻¹).1 = g.1ᴴ := by
  have hU : g.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have h1 : g.1ᴴ * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : g.1 * (g⁻¹).1 = 1 := Subtype.ext_iff.mp (mul_inv_cancel g)
  calc
    (g⁻¹).1 = (g.1ᴴ * g.1) * (g⁻¹).1 := by rw [h1, Matrix.one_mul]
    _ = g.1ᴴ * (g.1 * (g⁻¹).1) := by rw [Matrix.mul_assoc]
    _ = g.1ᴴ := by rw [h2, Matrix.mul_one]

theorem suHermImagPart_conj_sun {N : ℕ} (g : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    suHermImagPart (g.1 * M * (g⁻¹).1) = g.1 * suHermImagPart M * (g⁻¹).1 := by
  have hginv : (g⁻¹).1 = g.1ᴴ := sun_inv_val_eq_conjTranspose g
  unfold suHermImagPart
  have hct : (g.1 * M * (g⁻¹).1)ᴴ = g.1 * Mᴴ * (g⁻¹).1 := by
    rw [hginv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hct]
  have hsub : g.1 * M * (g⁻¹).1 - g.1 * Mᴴ * (g⁻¹).1 = g.1 * (M - Mᴴ) * (g⁻¹).1 := by
    simp only [mul_sub, sub_mul]
  rw [hsub, Matrix.mul_smul, Matrix.smul_mul]

theorem suForceProj_conj_sun {N : ℕ} (g : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    suForceProj (g.1 * M * (g⁻¹).1) = g.1 * suForceProj M * (g⁻¹).1 := by
  have hH := suHermImagPart_conj_sun g M
  have htr : (suHermImagPart (g.1 * M * (g⁻¹).1)).trace = (suHermImagPart M).trace := by
    rw [hH, Matrix.trace_mul_cycle]
    have hinv : (g⁻¹).1 * g.1 = 1 := Subtype.ext_iff.mp (inv_mul_cancel g)
    rw [hinv, Matrix.one_mul]
  have hmul_inv : g.1 * (g⁻¹).1 = 1 := Subtype.ext_iff.mp (mul_inv_cancel g)
  unfold suForceProj
  dsimp only
  rw [htr, hH]
  set c : ℂ := (suHermImagPart M).trace / (N : ℂ)
  calc
    g.1 * suHermImagPart M * (g⁻¹).1 - c • (1 : Matrix (Fin N) (Fin N) ℂ)
        = g.1 * suHermImagPart M * (g⁻¹).1 - g.1 * (c • 1) * (g⁻¹).1 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hmul_inv]
    _ = g.1 * (suHermImagPart M - c • 1) * (g⁻¹).1 := by
          simp only [mul_sub, sub_mul]

theorem sunExp_conj_sun {N : ℕ} (g : SUN N)
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0)
    (hBH' : (g.1 * B * (g⁻¹).1).IsHermitian) (hBtr' : (g.1 * B * (g⁻¹).1).trace = 0)
    (t : ℝ) :
    sunExp (g.1 * B * (g⁻¹).1) hBH' hBtr' t = g * sunExp B hBH hBtr t * g⁻¹ := by
  apply Subtype.ext
  change TruthMines.Core.unitaryExp (g.1 * B * (g⁻¹).1) t =
    g.1 * TruthMines.Core.unitaryExp B t * (g⁻¹).1
  unfold TruthMines.Core.unitaryExp
  let u : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨g.1, (g⁻¹).1, Subtype.ext_iff.mp (mul_inv_cancel g), Subtype.ext_iff.mp (inv_mul_cancel g)⟩
  have harg : t • (Complex.I • (g.1 * B * (g⁻¹).1)) =
      (u : Matrix (Fin N) (Fin N) ℂ) * (t • (Complex.I • B)) * (↑u⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
    change t • (Complex.I • (g.1 * B * (g⁻¹).1)) = g.1 * (t • (Complex.I • B)) * (g⁻¹).1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [harg, Matrix.exp_units_conj u (t • (Complex.I • B))]
  rfl

theorem continuous_suForceProj {N : ℕ} :
    Continuous (suForceProj (N := N)) := by
  have hH_cont : Continuous (suHermImagPart (N := N)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hij : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) :=
      (continuous_apply j : Continuous fun r : Fin N → ℂ => r j).comp
        (continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M i)
    have hji : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => star (M j i)) :=
      continuous_star.comp
        ((continuous_apply i : Continuous fun r : Fin N → ℂ => r i).comp
          (continuous_apply j : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M j))
    have hfn : (fun M : Matrix (Fin N) (Fin N) ℂ => suHermImagPart M i j) =
        fun M => (-Complex.I / 2 : ℂ) * (M i j - star (M j i)) := by
      funext M
      simp [suHermImagPart]
    rw [hfn]
    exact Continuous.mul continuous_const (Continuous.sub hij hji)
  have htr_cont : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => (suHermImagPart M).trace) := by
    unfold Matrix.trace Matrix.diag
    refine continuous_finsetSum Finset.univ fun k _ => ?_
    exact (((continuous_apply k : Continuous fun r : Fin N → ℂ => r k).comp
      (continuous_apply k : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M k))).comp hH_cont
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hHij : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => suHermImagPart M i j) :=
    (((continuous_apply j : Continuous fun r : Fin N → ℂ => r j).comp
      (continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M i))).comp hH_cont
  have hfn2 : (fun M : Matrix (Fin N) (Fin N) ℂ => suForceProj M i j) =
      fun M => suHermImagPart M i j -
        ((suHermImagPart M).trace / (N : ℂ)) * (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
    funext M
    simp [suForceProj]
  rw [hfn2]
  exact Continuous.sub hHij (Continuous.mul (htr_cont.div_const _) continuous_const)

theorem continuous_sunExp_of_continuous {X : Type*} [TopologicalSpace X] {N : ℕ}
    (B : X → Matrix (Fin N) (Fin N) ℂ) (hB_cont : Continuous B)
    (hBH : ∀ x, (B x).IsHermitian) (hBtr : ∀ x, (B x).trace = 0) (t : ℝ) :
    Continuous (fun x => sunExp (B x) (hBH x) (hBtr x) t) := by
  have hexp : Continuous (fun x => TruthMines.Core.unitaryExp (B x) t) := by
    open scoped Matrix.Norms.Operator in
    have hB' : Continuous (fun x => Complex.I • B x) :=
      Continuous.const_smul hB_cont Complex.I
    open scoped Matrix.Norms.Operator in
    have harg : Continuous (fun x => t • (Complex.I • B x)) :=
      Continuous.const_smul hB' t
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_continuous.comp harg
  exact hexp.subtype_mk _

/-! ## Section 2: Multi-Step Open-Box 4D `SU(N)` Lie-Exponential Wilson Flow, Steepest-Descent
Action Derivative, and All-Step OS Positive-Window Locality -/

/-- Exact adjoint `SU(N)` conjugation law for `rootedIncidentHolonomy U e₀ p` whenever
`e₀ ∈ boundaryFinset p`. -/
theorem rootedIncidentHolonomy_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (g : Site4D L → SUN N) (U : GaugeConfig N L)
    (e₀ : Link4D L) {p : Plaquette4D L} (he : e₀ ∈ boundaryFinset p) :
    rootedIncidentHolonomy (gaugeTransform g U) e₀ p =
      g e₀.1 * rootedIncidentHolonomy U e₀ p * (g e₀.1)⁻¹ := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  unfold rootedIncidentHolonomy
  dsimp only
  by_cases h0 : e₀ = (x, μ)
  · simp only [h0, ↓reduceIte, gaugeTransform]
    rw [shiftSite_comm x ν μ]
    group
  · simp only [h0, ↓reduceIte]
    by_cases h1 : e₀ = (shiftSite x μ, ν)
    · simp only [h1, ↓reduceIte, gaugeTransform]
      rw [shiftSite_comm x ν μ]
      group
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e₀ = (shiftSite x ν, μ)
      · simp only [h2, ↓reduceIte, gaugeTransform]
        rw [shiftSite_comm x μ ν]
        group
      · simp only [h2, ↓reduceIte]
        have h3 : e₀ = (x, ν) := by
          rcases Finset.mem_image.mp he with ⟨k, _, hk⟩
          fin_cases k
          · exact absurd hk.symm h0
          · exact absurd hk.symm h1
          · exact absurd hk.symm h2
          · exact hk.symm
        simp only [h3, gaugeTransform]
        rw [shiftSite_comm x ν μ]
        group

/-- Sum of rooted holonomies over all box plaquettes `p ∈ B_plaq` incident to link `e`. -/
def boxRootedHolonomySum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_plaq : Finset (Plaquette4D L)) (U : GaugeConfig N L) (e : Link4D L) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ p ∈ B_plaq.filter (fun p => e ∈ boundaryFinset p), (rootedIncidentHolonomy U e p).1

theorem continuous_boxRootedHolonomySum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_plaq : Finset (Plaquette4D L)) (e : Link4D L) :
    Continuous (fun U : GaugeConfig N L => boxRootedHolonomySum B_plaq U e) := by
  unfold boxRootedHolonomySum
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hfn : (fun U : GaugeConfig N L =>
      (∑ p ∈ B_plaq.filter (fun p => e ∈ boundaryFinset p),
        (rootedIncidentHolonomy U e p).1) i j) =
      fun U => ∑ p ∈ B_plaq.filter (fun p => e ∈ boundaryFinset p),
        (rootedIncidentHolonomy U e p).1 i j := by
    funext U
    simp [Matrix.sum_apply]
  rw [hfn]
  refine continuous_finsetSum _ fun p _ => ?_
  exact (((continuous_apply j : Continuous fun r : Fin N → ℂ => r j).comp
    (continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M i))).comp
    (continuous_rootedIncidentHolonomy e p)

theorem boxRootedHolonomySum_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_plaq : Finset (Plaquette4D L)) (g : Site4D L → SUN N)
    (U : GaugeConfig N L) (e : Link4D L) :
    boxRootedHolonomySum B_plaq (gaugeTransform g U) e =
      (g e.1).1 * boxRootedHolonomySum B_plaq U e * ((g e.1)⁻¹).1 := by
  unfold boxRootedHolonomySum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have he : e ∈ boundaryFinset p := (Finset.mem_filter.mp hp).2
  rw [rootedIncidentHolonomy_gaugeTransform g U e he]
  rfl

/-- Exact algebraic trace identity `Re(i Tr(M · suForceProj M)) = -∑_{i, j} ‖(suForceProj M)_{i j}‖²`
driving steepest descent of the box-restricted Wilson action. -/
theorem re_I_mul_trace_mul_suForceProj {N : ℕ} (hN : 1 ≤ N)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    (Complex.I * (M * suForceProj M).trace).re =
      -∑ i : Fin N, ∑ j : Fin N, ‖suForceProj M i j‖ ^ 2 := by
  set H := suHermImagPart M
  set B := suForceProj M
  have hBH : B.IsHermitian := suForceProj_isHermitian M
  have hBtr : B.trace = 0 := suForceProj_trace_eq_zero hN M
  have hconj : star (Complex.I * (M * B).trace) = -Complex.I * (Mᴴ * B).trace := by
    rw [star_mul', Complex.star_def, Complex.conj_I]
    have htr_ct : star (M * B).trace = ((M * B)ᴴ).trace := by
      unfold Matrix.trace Matrix.diag
      simp only [Complex.star_def, map_sum, Matrix.conjTranspose_apply]
    rw [← Complex.star_def, htr_ct, Matrix.conjTranspose_mul, hBH.eq, Matrix.trace_mul_comm]
  have hre : (Complex.I * (M * B).trace).re = -(H * B).trace.re := by
    have h2 : 2 * (Complex.I * (M * B).trace).re =
        (Complex.I * (M * B).trace + star (Complex.I * (M * B).trace)).re := by
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    have hHB : Complex.I * (M * B).trace + (-Complex.I * (Mᴴ * B).trace) =
        (-2 : ℂ) * (H * B).trace := by
      have hsub_tr : (M * B).trace - (Mᴴ * B).trace = ((M - Mᴴ) * B).trace := by
        rw [sub_mul, Matrix.trace_sub]
      calc
        Complex.I * (M * B).trace + (-Complex.I * (Mᴴ * B).trace)
            = Complex.I * ((M * B).trace - (Mᴴ * B).trace) := by ring
        _ = Complex.I * ((M - Mᴴ) * B).trace := by rw [hsub_tr]
        _ = (-2 : ℂ) * (((-Complex.I / 2 : ℂ) • (M - Mᴴ)) * B).trace := by
              rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
        _ = (-2 : ℂ) * (H * B).trace := rfl
    rw [hconj, hHB] at h2
    have hneg2 : ((-2 : ℂ) * (H * B).trace).re = -2 * (H * B).trace.re := by
      have hc : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith
  have hHB_eq : (H * B).trace = (B * B).trace := by
    have hH_decomp : H = B + ((H.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      dsimp only [B, suForceProj]; abel
    rw [hH_decomp, add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, hBtr, smul_zero, add_zero]
  have hBB_re : (B * B).trace.re = ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 := by
    have hBB : B * B = Bᴴ * B := by nth_rw 1 [← hBH.eq]
    rw [hBB]
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hsum_re : (∑ i : Fin N, ∑ j : Fin N, star (B j i) * B j i).re =
        ∑ i : Fin N, ∑ j : Fin N, (star (B j i) * B j i).re := by
      change Complex.reAddGroupHom _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_sum Complex.reAddGroupHom _ _
    rw [hsum_re, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, hHB_eq, hBB_re]

private theorem boxWilsonAction_singleLinkMultiplier_eq
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    (B_plaq : Finset (Plaquette4D L)) (U : GaugeConfig N L) (e₀ : Link4D L) (V : SUN N) :
    (∑ p ∈ B_plaq,
      (1 - ((plaquetteHolonomy (singleLinkMultiplier e₀ V * U) p).1.trace.re) / (N : ℝ))) =
    (∑ _p ∈ B_plaq, (1 : ℝ)) -
      ((∑ p ∈ B_plaq.filter (fun p => e₀ ∈ boundaryFinset p),
          ((rootedIncidentHolonomy U e₀ p).1 * V.1).trace.re) +
        ∑ p ∈ B_plaq.filter (fun p => e₀ ∉ boundaryFinset p),
          ((plaquetteHolonomy U p).1.trace.re)) / (N : ℝ) := by
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not B_plaq (fun p => e₀ ∈ boundaryFinset p)
      (fun p => ((plaquetteHolonomy (singleLinkMultiplier e₀ V * U) p).1.trace.re))).symm
  have hpos :
      (∑ p ∈ B_plaq.filter (fun p => e₀ ∈ boundaryFinset p),
        ((plaquetteHolonomy (singleLinkMultiplier e₀ V * U) p).1.trace.re)) =
      ∑ p ∈ B_plaq.filter (fun p => e₀ ∈ boundaryFinset p),
        ((rootedIncidentHolonomy U e₀ p).1 * V.1).trace.re := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have he : e₀ ∈ boundaryFinset p := (Finset.mem_filter.mp hp).2
    have hr := re_trace_plaquette_singleLinkMultiplier hL U e₀ V p
    simp only [he, ↓reduceIte] at hr
    exact hr
  have hneg :
      (∑ p ∈ B_plaq.filter (fun p => ¬ e₀ ∈ boundaryFinset p),
        ((plaquetteHolonomy (singleLinkMultiplier e₀ V * U) p).1.trace.re)) =
      ∑ p ∈ B_plaq.filter (fun p => e₀ ∉ boundaryFinset p),
        ((plaquetteHolonomy U p).1.trace.re) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : e₀ ∉ boundaryFinset p := (Finset.mem_filter.mp hp).2
    have hr := re_trace_plaquette_singleLinkMultiplier hL U e₀ V p
    simp only [hne, ↓reduceIte] at hr
    exact hr
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsplit, hpos, hneg]

/-- **Exact Single-Link Infinitesimal Action Steepest-Descent Identity**:
Updating link `e₀` along `t ↦ singleLinkMultiplier e₀ (sunExp (suForceProj M) ... (-t)) * U`
(with `M = boxRootedHolonomySum B_plaq U e₀`) decreases the box-restricted Wilson action
`∑_{p ∈ B_plaq} (1 - Re Tr(U_p) / N)` at exact rate
`-(1 / N) ∑_{i, j} ‖(suForceProj M)_{i j}‖² ≤ 0` at `t = 0`. -/
theorem hasDerivAt_boxWilsonAction_singleLink_flow_zero
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    (B_plaq : Finset (Plaquette4D L)) (U : GaugeConfig N L) (e₀ : Link4D L) :
    let M := boxRootedHolonomySum B_plaq U e₀
    let B := suForceProj M
    HasDerivAt
      (fun t : ℝ =>
        ∑ p ∈ B_plaq,
          (1 - ((plaquetteHolonomy
            (singleLinkMultiplier e₀
              (sunExp B (suForceProj_isHermitian M) (suForceProj_trace_eq_zero hN M) (-t)) * U)
            p).1.trace.re) / (N : ℝ)))
      (-((∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) / (N : ℝ)))
      0 := by
  intro M B
  have hrew :
      (fun t : ℝ =>
        ∑ p ∈ B_plaq,
          (1 - ((plaquetteHolonomy
            (singleLinkMultiplier e₀
              (sunExp B (suForceProj_isHermitian M) (suForceProj_trace_eq_zero hN M) (-t)) * U)
            p).1.trace.re) / (N : ℝ))) =
      fun t : ℝ =>
        (∑ _p ∈ B_plaq, (1 : ℝ)) -
          ((∑ p ∈ B_plaq.filter (fun p => e₀ ∈ boundaryFinset p),
              ((rootedIncidentHolonomy U e₀ p).1 *
                TruthMines.Core.unitaryExp B (-t)).trace.re) +
            ∑ p ∈ B_plaq.filter (fun p => e₀ ∉ boundaryFinset p),
              ((plaquetteHolonomy U p).1.trace.re)) / (N : ℝ) :=
    funext fun t =>
      boxWilsonAction_singleLinkMultiplier_eq hL B_plaq U e₀
        (sunExp B (suForceProj_isHermitian M) (suForceProj_trace_eq_zero hN M) (-t))
  have hsumM :
      ∀ t : ℝ,
        (∑ p ∈ B_plaq.filter (fun p => e₀ ∈ boundaryFinset p),
          ((rootedIncidentHolonomy U e₀ p).1 * TruthMines.Core.unitaryExp B (-t)).trace.re) =
        ∑ i : Fin N, (TruthMines.Core.unitaryExpCurve M (-B) t i i).re := by
    intro t
    have hexp_neg : TruthMines.Core.unitaryExp B (-t) = TruthMines.Core.unitaryExp (-B) t := by
      unfold TruthMines.Core.unitaryExp
      have harg : (-t) • (Complex.I • B) = t • (Complex.I • (-B)) := by
        rw [neg_smul, smul_neg, smul_neg]
      rw [harg]
    have h1 :
        (∑ p ∈ B_plaq.filter (fun p => e₀ ∈ boundaryFinset p),
          ((rootedIncidentHolonomy U e₀ p).1 * TruthMines.Core.unitaryExp B (-t)).trace) =
        (M * TruthMines.Core.unitaryExp (-B) t).trace := by
      dsimp only [M, boxRootedHolonomySum]
      rw [hexp_neg, Finset.sum_mul]
      unfold Matrix.trace Matrix.diag
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by simp [Matrix.sum_apply]
    have h2 :
        (∑ p ∈ B_plaq.filter (fun p => e₀ ∈ boundaryFinset p),
          ((rootedIncidentHolonomy U e₀ p).1 * TruthMines.Core.unitaryExp B (-t)).trace.re) =
        (∑ p ∈ B_plaq.filter (fun p => e₀ ∈ boundaryFinset p),
          ((rootedIncidentHolonomy U e₀ p).1 * TruthMines.Core.unitaryExp B (-t)).trace).re := by
      change _ = Complex.reAddGroupHom _
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h2, h1]
    unfold TruthMines.Core.unitaryExpCurve Matrix.trace Matrix.diag
    change Complex.reAddGroupHom (∑ i : Fin N, _) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [hrew]
  have hfn_sum :
      (fun t : ℝ =>
        (∑ _p ∈ B_plaq, (1 : ℝ)) -
          ((∑ p ∈ B_plaq.filter (fun p => e₀ ∈ boundaryFinset p),
              ((rootedIncidentHolonomy U e₀ p).1 *
                TruthMines.Core.unitaryExp B (-t)).trace.re) +
            ∑ p ∈ B_plaq.filter (fun p => e₀ ∉ boundaryFinset p),
              ((plaquetteHolonomy U p).1.trace.re)) / (N : ℝ)) =
      fun t : ℝ =>
        (∑ _p ∈ B_plaq, (1 : ℝ)) -
          ((∑ i : Fin N, (TruthMines.Core.unitaryExpCurve M (-B) t i i).re) +
            ∑ p ∈ B_plaq.filter (fun p => e₀ ∉ boundaryFinset p),
              ((plaquetteHolonomy U p).1.trace.re)) / (N : ℝ) := by
    funext t
    rw [hsumM t]
  rw [hfn_sum]
  have hdiag_deriv :
      HasDerivAt (fun t : ℝ => ∑ i : Fin N, (TruthMines.Core.unitaryExpCurve M (-B) t i i).re)
        (-(Complex.I * (M * B).trace).re) 0 := by
    have hd : HasDerivAt
        (fun s : ℝ => ∑ i : Fin N, (TruthMines.Core.unitaryExpCurve M (-B) s i i).re)
        (∑ i : Fin N,
          (((TruthMines.Core.unitaryExpCurve M (-B) 0 * (Complex.I • (-B))) i i).re)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (TruthMines.Core.hasDerivAt_unitaryExpCurve_entry M (-B) i i 0)
    have hval :
        (∑ i : Fin N,
          (((TruthMines.Core.unitaryExpCurve M (-B) 0 * (Complex.I • (-B))) i i).re)) =
        -(Complex.I * (M * B).trace).re := by
      rw [TruthMines.Core.unitaryExpCurve_deriv_zero, Matrix.mul_neg, smul_neg]
      have heq : (∑ i : Fin N, ((-(Complex.I • (M * B))) i i).re) =
          -(∑ i : Fin N, ((Complex.I • (M * B)) i i).re) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [heq]
      congr 1
      unfold Matrix.trace Matrix.diag
      rw [Finset.mul_sum]
      change _ = Complex.reAddGroupHom _
      rw [map_sum]
      rfl
    rwa [hval] at hd
  let c₁ : ℝ := ∑ _p ∈ B_plaq, (1 : ℝ)
  let c₂ : ℝ :=
    ∑ p ∈ B_plaq.filter (fun p => e₀ ∉ boundaryFinset p), ((plaquetteHolonomy U p).1.trace.re)
  have hfull :
      HasDerivAt
        (fun t : ℝ =>
          c₁ - ((∑ i : Fin N, (TruthMines.Core.unitaryExpCurve M (-B) t i i).re) + c₂) / (N : ℝ))
        (0 - (-(Complex.I * (M * B).trace).re + 0) / (N : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) c₁).sub
      ((hdiag_deriv.add (hasDerivAt_const (0 : ℝ) c₂)).div_const (N : ℝ))
  have htarget :
      0 - (-(Complex.I * (M * B).trace).re + 0) / (N : ℝ) =
        -((∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) / (N : ℝ)) := by
    rw [re_I_mul_trace_mul_suForceProj hN M]
    ring
  rwa [htarget] at hfull

/-- One exact `SU(N)` Lie-group exponential Wilson-flow step on interior box links `B_int` driven
by box plaquettes `B_plaq`, with Dirichlet frozen exterior links `e ∉ B_int`. -/
noncomputable def openBoxLieFlowStep {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L))
    (dt : ℝ) (U : GaugeConfig N L) : GaugeConfig N L :=
  fun e =>
    if e ∈ B_int then
      let M := boxRootedHolonomySum B_plaq U e
      sunExp (suForceProj M) (suForceProj_isHermitian M) (suForceProj_trace_eq_zero hN M) (-dt) *
        U e
    else
      U e

/-- `S`-step iterated open-box `SU(N)` Lie-group exponential Wilson flow on `GaugeConfig N L`. -/
noncomputable def openBoxLieFlow {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L))
    (dt : ℝ) : ℕ → GaugeConfig N L → GaugeConfig N L
  | 0, U => U
  | s + 1, U => openBoxLieFlowStep hN B_int B_plaq dt (openBoxLieFlow hN B_int B_plaq dt s U)

theorem continuous_openBoxLieFlowStep {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L)) (dt : ℝ) :
    Continuous (openBoxLieFlowStep (N := N) hN B_int B_plaq dt) := by
  refine continuous_pi fun e => ?_
  unfold openBoxLieFlowStep
  by_cases he : e ∈ B_int
  · simp only [he, ↓reduceIte]
    have hB_cont : Continuous (fun U : GaugeConfig N L =>
        suForceProj (boxRootedHolonomySum B_plaq U e)) :=
      continuous_suForceProj.comp (continuous_boxRootedHolonomySum B_plaq e)
    have hexp_cont : Continuous (fun U : GaugeConfig N L =>
        sunExp (suForceProj (boxRootedHolonomySum B_plaq U e))
          (suForceProj_isHermitian _) (suForceProj_trace_eq_zero hN _) (-dt)) :=
      continuous_sunExp_of_continuous _ hB_cont
        (fun U => suForceProj_isHermitian _) (fun U => suForceProj_trace_eq_zero hN _) (-dt)
    exact hexp_cont.mul (continuous_apply e)
  · simp only [he, ↓reduceIte]
    exact continuous_apply e

theorem continuous_openBoxLieFlow {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L)) (dt : ℝ) (S : ℕ) :
    Continuous (openBoxLieFlow (N := N) hN B_int B_plaq dt S) := by
  induction S with
  | zero => exact continuous_id
  | succ s ih =>
      exact (continuous_openBoxLieFlowStep hN B_int B_plaq dt).comp ih

theorem openBoxLieFlowStep_gaugeTransform {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L))
    (dt : ℝ) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    openBoxLieFlowStep hN B_int B_plaq dt (gaugeTransform g U) =
      gaugeTransform g (openBoxLieFlowStep hN B_int B_plaq dt U) := by
  funext e
  unfold openBoxLieFlowStep
  by_cases he : e ∈ B_int
  · simp only [he, ↓reduceIte, gaugeTransform]
    set M := boxRootedHolonomySum B_plaq U e
    have hMg : boxRootedHolonomySum B_plaq (gaugeTransform g U) e =
        (g e.1).1 * M * ((g e.1)⁻¹).1 :=
      boxRootedHolonomySum_gaugeTransform B_plaq g U e
    have hBg : suForceProj (boxRootedHolonomySum B_plaq (gaugeTransform g U) e) =
        (g e.1).1 * suForceProj M * ((g e.1)⁻¹).1 := by
      rw [hMg, suForceProj_conj_sun]
    have hexp :
        ∀ (B' : Matrix (Fin N) (Fin N) ℂ) (h1 : B'.IsHermitian) (h2 : B'.trace = 0),
          B' = (g e.1).1 * suForceProj M * ((g e.1)⁻¹).1 →
          sunExp B' h1 h2 (-dt) =
            g e.1 * sunExp (suForceProj M)
              (suForceProj_isHermitian M) (suForceProj_trace_eq_zero hN M) (-dt) * (g e.1)⁻¹ := by
      intro B' h1 h2 hEq
      subst hEq
      exact sunExp_conj_sun (g e.1)
        (suForceProj_isHermitian M) (suForceProj_trace_eq_zero hN M) h1 h2 (-dt)
    rw [hexp _ _ _ hBg]
    group
  · simp [he, gaugeTransform]

theorem openBoxLieFlow_gaugeTransform {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L))
    (dt : ℝ) (S : ℕ) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    openBoxLieFlow hN B_int B_plaq dt S (gaugeTransform g U) =
      gaugeTransform g (openBoxLieFlow hN B_int B_plaq dt S U) := by
  induction S with
  | zero => rfl
  | succ s ih =>
      dsimp only [openBoxLieFlow]
      rw [ih, openBoxLieFlowStep_gaugeTransform]

theorem openBoxLieFlow_congr_of_window {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {r : ℕ}
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L))
    (hB_plaq : ∀ p ∈ B_plaq, ∀ e ∈ boundaryFinset p, IsClosedPosHalfLink r e)
    (dt : ℝ) (S : ℕ) {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsClosedPosHalfLink r e → U₁ e = U₂ e) :
    ∀ e : Link4D L, IsClosedPosHalfLink r e →
      openBoxLieFlow hN B_int B_plaq dt S U₁ e =
        openBoxLieFlow hN B_int B_plaq dt S U₂ e := by
  induction S with
  | zero => exact heq
  | succ s ih =>
      intro e he_win
      dsimp only [openBoxLieFlow, openBoxLieFlowStep]
      set V₁ := openBoxLieFlow hN B_int B_plaq dt s U₁
      set V₂ := openBoxLieFlow hN B_int B_plaq dt s U₂
      by_cases he : e ∈ B_int
      · simp only [he, ↓reduceIte]
        have hM_eq : boxRootedHolonomySum B_plaq V₁ e = boxRootedHolonomySum B_plaq V₂ e := by
          unfold boxRootedHolonomySum
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_mem : p ∈ B_plaq := (Finset.mem_filter.mp hp).1
          have hl0 : V₁ (p.1.1, p.1.2.1) = V₂ (p.1.1, p.1.2.1) :=
            ih _ (hB_plaq p hp_mem _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
          have hl1 : V₁ (shiftSite p.1.1 p.1.2.1, p.1.2.2) =
              V₂ (shiftSite p.1.1 p.1.2.1, p.1.2.2) :=
            ih _ (hB_plaq p hp_mem _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))
          have hl2 : V₁ (shiftSite p.1.1 p.1.2.2, p.1.2.1) =
              V₂ (shiftSite p.1.1 p.1.2.2, p.1.2.1) :=
            ih _ (hB_plaq p hp_mem _ (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩))
          have hl3 : V₁ (p.1.1, p.1.2.2) = V₂ (p.1.1, p.1.2.2) :=
            ih _ (hB_plaq p hp_mem _ (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩))
          unfold rootedIncidentHolonomy
          rw [hl0, hl1, hl2, hl3]
        have hVe : V₁ e = V₂ e := ih e he_win
        simp only [hM_eq, hVe]
      · simp only [he, ↓reduceIte]
        exact ih e he_win

/-- Concrete positive-window sub-box plaquette filter: keeps all plaquettes in `Plaquette4D L`
satisfying a spatial/spacetime predicate `P_plaq` whose `4` boundary links lie in
`IsClosedPosHalfLink r`. -/
def posWindowSubboxPlaquettes {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (r : ℕ) (P_plaq : Plaquette4D L → Bool) : Finset (Plaquette4D L) :=
  Finset.univ.filter (fun p =>
    P_plaq p && decide (∀ e ∈ boundaryFinset p, IsClosedPosHalfLink r e))

theorem mem_posWindowSubboxPlaquettes_isClosedPosHalfLink
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (r : ℕ) (P_plaq : Plaquette4D L → Bool)
    {p : Plaquette4D L} (hp : p ∈ posWindowSubboxPlaquettes r P_plaq) :
    ∀ e ∈ boundaryFinset p, IsClosedPosHalfLink r e := by
  have h1 := (Finset.mem_filter.mp hp).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.2

/-- Open-box `S`-step Lie-exponential Wilson-flowed plaquette defect
`Y(U) = 1 - (1 / N) Re Tr(U_{p₀}^{(S)}) ∈ [0, 2]`. -/
noncomputable def openBoxFlowPlaquetteDefect {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L))
    (dt : ℝ) (S : ℕ) (p₀ : Plaquette4D L) (U : GaugeConfig N L) : ℝ :=
  1 - ((plaquetteHolonomy (openBoxLieFlow hN B_int B_plaq dt S U) p₀).1.trace.re) / (N : ℝ)

theorem openBoxFlowPlaquetteDefect_bounds {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L))
    (dt : ℝ) (S : ℕ) (p₀ : Plaquette4D L) (U : GaugeConfig N L) :
    0 ≤ openBoxFlowPlaquetteDefect hN B_int B_plaq dt S p₀ U ∧
      openBoxFlowPlaquetteDefect hN B_int B_plaq dt S p₀ U ≤ 2 := by
  unfold openBoxFlowPlaquetteDefect
  set V := openBoxLieFlow hN B_int B_plaq dt S U
  have hnn := plaquetteDefect_nonneg hN V p₀
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |((plaquetteHolonomy V p₀).1.trace.re) / (N : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
    exact abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy V p₀).2).1)
  have hge : -1 ≤ ((plaquetteHolonomy V p₀).1.trace.re) / (N : ℝ) := (abs_le.mp habs).1
  exact ⟨hnn, by linarith⟩

/-- **Exact All-Step 4D OS Positive-Window Locality of Multi-Step Open-Box `SU(N)` Lie-Group
Wilson Flow**:
Whenever `B_plaq` and `p₀` lie inside `IsClosedPosHalfLink r` (`r = 2 m`), the `S`-step flowed
plaquette defect `openBoxFlowPlaquetteDefect hN B_int B_plaq dt S p₀` satisfies
`IsMultiTimePosWindowObservable r` for **every** `S : ℕ` and `dt : ℝ`. -/
theorem isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {r : ℕ}
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L))
    (hB_plaq : ∀ p ∈ B_plaq, ∀ e ∈ boundaryFinset p, IsClosedPosHalfLink r e)
    (dt : ℝ) (S : ℕ) (p₀ : Plaquette4D L)
    (hp₀ : ∀ e ∈ boundaryFinset p₀, IsClosedPosHalfLink r e) :
    IsMultiTimePosWindowObservable r
      (openBoxFlowPlaquetteDefect (N := N) hN B_int B_plaq dt S p₀) where
  continuous := by
    unfold openBoxFlowPlaquetteDefect
    have hV : Continuous (openBoxLieFlow (N := N) hN B_int B_plaq dt S) :=
      continuous_openBoxLieFlow hN B_int B_plaq dt S
    have hhol : Continuous (fun U : GaugeConfig N L =>
        (plaquetteHolonomy (openBoxLieFlow hN B_int B_plaq dt S U) p₀).1) :=
      continuous_subtype_val.comp ((continuous_plaquetteHolonomy p₀).comp hV)
    have htr : Continuous (fun U : GaugeConfig N L =>
        ((plaquetteHolonomy (openBoxLieFlow hN B_int B_plaq dt S U) p₀).1.trace.re)) := by
      have hsum : (fun U : GaugeConfig N L =>
          ((plaquetteHolonomy (openBoxLieFlow hN B_int B_plaq dt S U) p₀).1.trace.re)) =
          fun U => ∑ i : Fin N,
            (((plaquetteHolonomy (openBoxLieFlow hN B_int B_plaq dt S U) p₀).1 i i).re) := by
        funext U
        change Complex.reAddGroupHom (∑ i : Fin N, _) = _
        exact map_sum Complex.reAddGroupHom _ _
      rw [hsum]
      refine continuous_finsetSum _ fun i _ => ?_
      exact Complex.continuous_re.comp
        ((((continuous_apply i : Continuous fun r : Fin N → ℂ => r i).comp
          (continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M i))).comp hhol)
    exact continuous_const.sub (htr.div_const _)
  gaugeInvariant g U := by
    unfold openBoxFlowPlaquetteDefect
    rw [openBoxLieFlow_gaugeTransform, trace_plaquetteHolonomy_gaugeTransform]
  posWindow U₁ U₂ heq := by
    unfold openBoxFlowPlaquetteDefect
    have hflow := openBoxLieFlow_congr_of_window hN B_int B_plaq hB_plaq dt S heq
    have hl0 := hflow _ (hp₀ _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
    have hl1 := hflow _ (hp₀ _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))
    have hl2 := hflow _ (hp₀ _ (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩))
    have hl3 := hflow _ (hp₀ _ (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩))
    dsimp only [plaquetteBoundaryLinks] at hl0 hl1 hl2 hl3
    have hhol :
        plaquetteHolonomy (openBoxLieFlow hN B_int B_plaq dt S U₁) p₀ =
          plaquetteHolonomy (openBoxLieFlow hN B_int B_plaq dt S U₂) p₀ := by
      unfold plaquetteHolonomy
      rw [hl0, hl1, hl2, hl3]
    rw [hhol]

/-! ## Section 3: Continuous Smoothed Marginal-Rank Witness `F_ε`, Universal `S₃`-Symmetrized
Variance Bound `Var_β(F_ε) ≤ 1`, and Concrete Two-Scale Continuum Bridge -/

/-- Continuous odd clamped rank kernel `K_ε(z) = max (-1) (min 1 (z / ε)) ∈ [-1, 1]`. -/
noncomputable def smoothRankKernel (ε z : ℝ) : ℝ :=
  max (-1) (min 1 (z / ε))

private theorem clamp1_neg (t : ℝ) :
    max (-1 : ℝ) (min 1 (-t)) = -max (-1 : ℝ) (min 1 t) := by
  rcases le_total t (-1) with ht_low | ht_mid
  · have h1 : min (1 : ℝ) t = t := min_eq_right (by linarith)
    have h2 : max (-1 : ℝ) t = -1 := max_eq_left ht_low
    have h3 : min (1 : ℝ) (-t) = 1 := min_eq_left (by linarith)
    have h4 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
    rw [h1, h2, h3, h4]; norm_num
  · rcases le_total t 1 with ht_hi | ht_big
    · have h1 : min (1 : ℝ) t = t := min_eq_right ht_hi
      have h2 : max (-1 : ℝ) t = t := max_eq_right ht_mid
      have h3 : min (1 : ℝ) (-t) = -t := min_eq_right (by linarith)
      have h4 : max (-1 : ℝ) (-t) = -t := max_eq_right (by linarith)
      rw [h1, h2, h3, h4]
    · have h1 : min (1 : ℝ) t = 1 := min_eq_left ht_big
      have h2 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
      have h3 : min (1 : ℝ) (-t) = -t := min_eq_right (by linarith)
      have h4 : max (-1 : ℝ) (-t) = -1 := max_eq_left (by linarith)
      rw [h1, h2, h3, h4]

private theorem clamp1_lip (s t : ℝ) :
    |max (-1 : ℝ) (min 1 s) - max (-1 : ℝ) (min 1 t)| ≤ |s - t| := by
  have hord : ∀ u v : ℝ, u ≤ v →
      0 ≤ max (-1 : ℝ) (min 1 v) - max (-1 : ℝ) (min 1 u) ∧
        max (-1 : ℝ) (min 1 v) - max (-1 : ℝ) (min 1 u) ≤ v - u := by
    intro u v huv
    have hmin : min (1 : ℝ) u ≤ min (1 : ℝ) v := min_le_min_left 1 huv
    have hmax : max (-1 : ℝ) (min 1 u) ≤ max (-1 : ℝ) (min 1 v) := max_le_max_left (-1) hmin
    refine ⟨sub_nonneg.mpr hmax, ?_⟩
    have hv_le : max (-1 : ℝ) (min 1 v) ≤ max (-1 : ℝ) (min 1 u) + (v - u) := by
      refine max_le ?_ ?_
      · linarith [le_max_left (-1 : ℝ) (min 1 u)]
      · rcases le_total 1 u with h1u | hu1
        · have hmu : min (1 : ℝ) u = 1 := min_eq_left h1u
          have hmv : min (1 : ℝ) v = 1 := min_eq_left (le_trans h1u huv)
          rw [hmu, hmv]
          linarith [le_max_right (-1 : ℝ) (1 : ℝ)]
        · have hmu : min (1 : ℝ) u = u := min_eq_right hu1
          rw [hmu]
          have hmv_le : min (1 : ℝ) v ≤ v := min_le_right 1 v
          linarith [le_max_right (-1 : ℝ) u]
    linarith
  rcases le_total s t with hst | hts
  · rcases hord s t hst with ⟨hnn, hle⟩
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle
  · rcases hord t s hts with ⟨hnn, hle⟩
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hle

theorem smoothRankKernel_neg (ε z : ℝ) :
    smoothRankKernel ε (-z) = -smoothRankKernel ε z := by
  unfold smoothRankKernel
  rw [neg_div]
  exact clamp1_neg (z / ε)

theorem abs_smoothRankKernel_le_one (ε z : ℝ) :
    |smoothRankKernel ε z| ≤ 1 := by
  unfold smoothRankKernel
  refine abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩

theorem smoothRankKernel_nonneg_of_nonneg {ε z : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) :
    0 ≤ smoothRankKernel ε z := by
  unfold smoothRankKernel
  have hdiv : 0 ≤ z / ε := div_nonneg hz (le_of_lt hε)
  exact le_trans (le_min zero_le_one hdiv) (le_max_right (-1) _)

theorem abs_smoothRankKernel_sub_le {ε a b : ℝ} (hε : 0 < ε) :
    |smoothRankKernel ε a - smoothRankKernel ε b| ≤ |a - b| / ε := by
  unfold smoothRankKernel
  have h1 := clamp1_lip (a / ε) (b / ε)
  have h2 : |a / ε - b / ε| = |a - b| / ε := by
    rw [← sub_div, abs_div, abs_of_pos hε]
  rwa [h2] at h1

theorem continuous_smoothRankKernel_pair (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ => smoothRankKernel ε (p.1 - p.2)) := by
  unfold smoothRankKernel
  exact continuous_const.max (continuous_const.min ((continuous_fst.sub continuous_snd).div_const ε))

private theorem smoothRankKernel_sorted_triple_le_one {ε : ℝ} (hε : 0 < ε)
    {y₁ y₂ y₃ : ℝ} (h12 : y₁ ≤ y₂) (h23 : y₂ ≤ y₃) :
    smoothRankKernel ε (y₁ - y₂) * smoothRankKernel ε (y₁ - y₃) +
      smoothRankKernel ε (y₂ - y₁) * smoothRankKernel ε (y₂ - y₃) +
      smoothRankKernel ε (y₃ - y₁) * smoothRankKernel ε (y₃ - y₂) ≤ 1 := by
  set a := smoothRankKernel ε (y₂ - y₁)
  set b := smoothRankKernel ε (y₃ - y₂)
  set c := smoothRankKernel ε (y₃ - y₁)
  have ha0 : 0 ≤ a := smoothRankKernel_nonneg_of_nonneg hε (sub_nonneg.mpr h12)
  have hb0 : 0 ≤ b := smoothRankKernel_nonneg_of_nonneg hε (sub_nonneg.mpr h23)
  have ha1 : a ≤ 1 := (abs_le.mp (abs_smoothRankKernel_le_one ε (y₂ - y₁))).2
  have hb1 : b ≤ 1 := (abs_le.mp (abs_smoothRankKernel_le_one ε (y₃ - y₂))).2
  have hc1 : c ≤ 1 := (abs_le.mp (abs_smoothRankKernel_le_one ε (y₃ - y₁))).2
  have hneg12 : smoothRankKernel ε (y₁ - y₂) = -a := by
    have : y₁ - y₂ = -(y₂ - y₁) := by ring
    rw [this, smoothRankKernel_neg]
  have hneg13 : smoothRankKernel ε (y₁ - y₃) = -c := by
    have : y₁ - y₃ = -(y₃ - y₁) := by ring
    rw [this, smoothRankKernel_neg]
  have hneg23 : smoothRankKernel ε (y₂ - y₃) = -b := by
    have : y₂ - y₃ = -(y₃ - y₂) := by ring
    rw [this, smoothRankKernel_neg]
  rw [hneg12, hneg13, hneg23]
  have hident : 1 - ((-a) * (-c) + a * (-b) + c * b) = (1 - c) * (a + b) + (1 - a) * (1 - b) := by
    ring
  have hnn : 0 ≤ (1 - c) * (a + b) + (1 - a) * (1 - b) := by
    nlinarith [ha0, hb0, ha1, hb1, hc1]
  linarith

/-- **Pointwise `S₃` Triple-Cyclic Inequality for `smoothRankKernel`**:
For all `x₁, x₂, x₃ ∈ ℝ` and `ε > 0`,
`K_ε(x₁ - x₂) K_ε(x₁ - x₃) + K_ε(x₂ - x₁) K_ε(x₂ - x₃) + K_ε(x₃ - x₁) K_ε(x₃ - x₂) ≤ 1`. -/
theorem smoothRankKernel_cyclic_triple_le_one {ε : ℝ} (hε : 0 < ε) (x₁ x₂ x₃ : ℝ) :
    smoothRankKernel ε (x₁ - x₂) * smoothRankKernel ε (x₁ - x₃) +
      smoothRankKernel ε (x₂ - x₁) * smoothRankKernel ε (x₂ - x₃) +
      smoothRankKernel ε (x₃ - x₁) * smoothRankKernel ε (x₃ - x₂) ≤ 1 := by
  let S (a b c : ℝ) : ℝ :=
    smoothRankKernel ε (a - b) * smoothRankKernel ε (a - c) +
      smoothRankKernel ε (b - a) * smoothRankKernel ε (b - c) +
      smoothRankKernel ε (c - a) * smoothRankKernel ε (c - b)
  have hswap23 : ∀ a b c : ℝ, S a b c = S a c b := fun a b c => by dsimp [S]; ring
  have hswap12 : ∀ a b c : ℝ, S a b c = S b a c := fun a b c => by dsimp [S]; ring
  change S x₁ x₂ x₃ ≤ 1
  rcases le_total x₁ x₂ with h12 | h21
  · rcases le_total x₂ x₃ with h23 | h32
    · exact smoothRankKernel_sorted_triple_le_one hε h12 h23
    · rcases le_total x₁ x₃ with h13 | h31
      · rw [hswap23 x₁ x₂ x₃]
        exact smoothRankKernel_sorted_triple_le_one hε h13 h32
      · rw [hswap23 x₁ x₂ x₃, hswap12 x₁ x₃ x₂]
        exact smoothRankKernel_sorted_triple_le_one hε h31 h12
  · rcases le_total x₁ x₃ with h13 | h31
    · rw [hswap12 x₁ x₂ x₃]
      exact smoothRankKernel_sorted_triple_le_one hε h21 h13
    · rcases le_total x₂ x₃ with h23 | h32
      · rw [hswap12 x₁ x₂ x₃, hswap23 x₂ x₁ x₃]
        exact smoothRankKernel_sorted_triple_le_one hε h23 h31
      · rw [hswap12 x₁ x₂ x₃, hswap23 x₂ x₁ x₃, hswap12 x₂ x₃ x₁]
        exact smoothRankKernel_sorted_triple_le_one hε h32 h21

/-- **Continuous Smoothed Antisymmetric Marginal-Rank Witness on `GaugeConfig N L`**:
`F_ε(U) = √3 · 𝔼_{U' ∼ μ_β}[K_ε(Y(U) - Y(U'))]`. -/
noncomputable def smoothedMarginalRankWitness
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β ε : ℝ) (Y : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ :=
  fun U =>
    Real.sqrt 3 *
      wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U - Y U'))

private theorem integral_double_swap_m55
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (Φ : GaugeConfig N L → GaugeConfig N L → ℝ)
    (hΦ : Continuous (fun p : GaugeConfig N L × GaugeConfig N L => Φ p.1 p.2)) :
    (∫ U₁, (∫ U₂, Φ U₁ U₂ ∂(configHaar N L)) ∂(configHaar N L)) =
      ∫ U₁, (∫ U₂, Φ U₂ U₁ ∂(configHaar N L)) ∂(configHaar N L) := by
  let μ := configHaar N L
  have hint : Integrable (fun p : GaugeConfig N L × GaugeConfig N L => Φ p.1 p.2) (μ.prod μ) :=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_prod (fun p : GaugeConfig N L × GaugeConfig N L => Φ p.1 p.2) hint,
    integral_prod_symm (fun p : GaugeConfig N L × GaugeConfig N L => Φ p.1 p.2) hint]

private theorem continuous_unnormalizedRankIntegral_m55
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) :
    Continuous
      (fun U : GaugeConfig N L =>
        ∫ U' : GaugeConfig N L,
          smoothRankKernel ε (Y U - Y U') * boltzmannWeight β U' ∂(configHaar N L)) := by
  let g : ℝ → ℝ := fun y =>
    ∫ U' : GaugeConfig N L,
      smoothRankKernel ε (y - Y U') * boltzmannWeight β U' ∂(configHaar N L)
  suffices hg : Continuous g from hg.comp hY
  rw [Metric.continuous_iff]
  intro y δ hδ
  have hZ : 0 < partitionFunction N L β := partitionFunction_pos N L β
  refine ⟨δ * ε / partitionFunction N L β, div_pos (mul_pos hδ hε) hZ, fun y' hy' => ?_⟩
  have hcont1 : Continuous (fun U' : GaugeConfig N L =>
      smoothRankKernel ε (y' - Y U') * boltzmannWeight β U') :=
    ((continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)).mul
      (continuous_boltzmannWeight β)
  have hcont2 : Continuous (fun U' : GaugeConfig N L =>
      smoothRankKernel ε (y - Y U') * boltzmannWeight β U') :=
    ((continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)).mul
      (continuous_boltzmannWeight β)
  have hint1 : Integrable (fun U' : GaugeConfig N L =>
      smoothRankKernel ε (y' - Y U') * boltzmannWeight β U') (configHaar N L) :=
    hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U' : GaugeConfig N L =>
      smoothRankKernel ε (y - Y U') * boltzmannWeight β U') (configHaar N L) :=
    hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_bw : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
    (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq]
  dsimp only [g]
  rw [← integral_sub hint1 hint2]
  have hnorm_le :
      ‖∫ U' : GaugeConfig N L,
          (smoothRankKernel ε (y' - Y U') * boltzmannWeight β U' -
            smoothRankKernel ε (y - Y U') * boltzmannWeight β U') ∂(configHaar N L)‖ ≤
        ∫ U' : GaugeConfig N L,
          (|y' - y| / ε) * boltzmannWeight β U' ∂(configHaar N L) := by
    refine norm_integral_le_of_norm_le (hint_bw.const_mul (|y' - y| / ε))
      (Filter.Eventually.of_forall fun U' => ?_)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos (boltzmannWeight_pos β U')]
    have hdiff := abs_smoothRankKernel_sub_le (a := y' - Y U') (b := y - Y U') hε
    have hsub_eq : (y' - Y U') - (y - Y U') = y' - y := by ring
    rw [hsub_eq] at hdiff
    exact mul_le_mul_of_nonneg_right hdiff (le_of_lt (boltzmannWeight_pos β U'))
  rw [Real.norm_eq_abs] at hnorm_le
  have hrhs :
      (∫ U' : GaugeConfig N L, (|y' - y| / ε) * boltzmannWeight β U' ∂(configHaar N L)) =
        (|y' - y| / ε) * partitionFunction N L β := by
    unfold partitionFunction
    exact integral_const_mul (|y' - y| / ε) _
  rw [hrhs] at hnorm_le
  rw [Real.dist_eq] at hy'
  have hlt : (|y' - y| / ε) * partitionFunction N L β < δ := by
    have h1 : |y' - y| * partitionFunction N L β < δ * ε :=
      (lt_div_iff₀ hZ).mp hy'
    have h2 : (|y' - y| / ε) * partitionFunction N L β =
        (|y' - y| * partitionFunction N L β) / ε := by ring
    rw [h2]
    exact (div_lt_iff₀ hε).mpr h1
  exact lt_of_le_of_lt hnorm_le hlt

theorem continuous_smoothedMarginalRankWitness
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) :
    Continuous (smoothedMarginalRankWitness N L β ε Y) := by
  unfold smoothedMarginalRankWitness wilsonExpectation
  exact continuous_const.mul
    ((continuous_unnormalizedRankIntegral_m55 β hε hY).div_const _)

/-- `smoothedMarginalRankWitness` inherits `IsMultiTimePosWindowObservable r` from `Y`. -/
theorem isMultiTimePosWindowObservable_smoothedMarginalRankWitness
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {r : ℕ}
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Y : GaugeConfig N L → ℝ} (hY : IsMultiTimePosWindowObservable r Y) :
    IsMultiTimePosWindowObservable r (smoothedMarginalRankWitness N L β ε Y) where
  continuous := continuous_smoothedMarginalRankWitness β hε hY.continuous
  gaugeInvariant g U := by
    unfold smoothedMarginalRankWitness
    rw [hY.gaugeInvariant g U]
  posWindow U₁ U₂ heq := by
    unfold smoothedMarginalRankWitness
    rw [hY.posWindow U₁ U₂ heq]

/-- **Exact Mean Zero of `smoothedMarginalRankWitness`**:
`𝔼_β[F_ε] = 0` unconditionally for all `N, L, β, ε` and continuous `Y`. -/
theorem wilsonExpectation_smoothedMarginalRankWitness_eq_zero
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β ε : ℝ) {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) :
    wilsonExpectation N L β (smoothedMarginalRankWitness N L β ε Y) = 0 := by
  let μ := configHaar N L
  let Z := partitionFunction N L β
  have hZ : Z ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
  let Φ (U₁ U₂ : GaugeConfig N L) : ℝ :=
    smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₁ * boltzmannWeight β U₂
  have hΦ_cont : Continuous (fun p : GaugeConfig N L × GaugeConfig N L => Φ p.1 p.2) := by
    dsimp only [Φ]
    have hK : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
        smoothRankKernel ε (Y p.1 - Y p.2)) :=
      (continuous_smoothRankKernel_pair ε).comp
        ((hY.comp continuous_fst).prodMk (hY.comp continuous_snd))
    exact (hK.mul ((continuous_boltzmannWeight β).comp continuous_fst)).mul
      ((continuous_boltzmannWeight β).comp continuous_snd)
  have hanti : ∀ U₁ U₂ : GaugeConfig N L, Φ U₂ U₁ = -Φ U₁ U₂ := by
    intro U₁ U₂
    dsimp only [Φ]
    have hsub : Y U₂ - Y U₁ = -(Y U₁ - Y U₂) := by ring
    rw [hsub, smoothRankKernel_neg]
    ring
  have hswap := integral_double_swap_m55 Φ hΦ_cont
  have hneg_int :
      (∫ U₁, (∫ U₂, Φ U₂ U₁ ∂μ) ∂μ) = -(∫ U₁, (∫ U₂, Φ U₁ U₂ ∂μ) ∂μ) := by
    have hfn : (fun U₁ => ∫ U₂, Φ U₂ U₁ ∂μ) = fun U₁ => -(∫ U₂, Φ U₁ U₂ ∂μ) := by
      funext U₁
      rw [funext (fun U₂ => hanti U₁ U₂), integral_neg]
    rw [hfn, integral_neg]
  have hzero_int : (∫ U₁, (∫ U₂, Φ U₁ U₂ ∂μ) ∂μ) = 0 := by
    linarith [hswap, hneg_int]
  unfold wilsonExpectation smoothedMarginalRankWitness
  have hrewrite :
      (∫ U₁,
          (Real.sqrt 3 *
            ((∫ U₂, smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂ ∂μ) / Z)) *
            boltzmannWeight β U₁ ∂μ) / Z =
        (Real.sqrt 3 / (Z * Z)) * (∫ U₁, (∫ U₂, Φ U₁ U₂ ∂μ) ∂μ) := by
    have hinner : ∀ U₁ : GaugeConfig N L,
        (Real.sqrt 3 *
          ((∫ U₂, smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂ ∂μ) / Z)) *
            boltzmannWeight β U₁ =
        (Real.sqrt 3 / Z) * (∫ U₂, Φ U₁ U₂ ∂μ) := by
      intro U₁
      have hm :
          (∫ U₂, smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂ ∂μ) *
              boltzmannWeight β U₁ =
            ∫ U₂, Φ U₁ U₂ ∂μ := by
        rw [← integral_mul_const]
        congr 1; funext U₂; dsimp only [Φ]; ring
      calc
        (Real.sqrt 3 *
            ((∫ U₂, smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂ ∂μ) / Z)) *
              boltzmannWeight β U₁
            = (Real.sqrt 3 / Z) *
                ((∫ U₂, smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂ ∂μ) *
                  boltzmannWeight β U₁) := by ring
        _ = (Real.sqrt 3 / Z) * (∫ U₂, Φ U₁ U₂ ∂μ) := by rw [hm]
    rw [funext hinner, integral_const_mul]
    dsimp only [Z]
    ring
  change (∫ U₁,
      (Real.sqrt 3 *
        ((∫ U₂, smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂ ∂μ) / Z)) *
        boltzmannWeight β U₁ ∂μ) / Z = 0
  rw [hrewrite, hzero_int, mul_zero]

/-- **Universal Distribution-Free `S₃`-Symmetrized Variance Bound `Var_β(F_ε) ≤ 1`**:
For **every** `N : ℕ`, `L : Fin 4 → ℕ`, `β ∈ ℝ`, `ε > 0`, and continuous observable
`Y : GaugeConfig N L → ℝ`,
`wilsonVariance N L β (smoothedMarginalRankWitness N L β ε Y) ≤ 1`. -/
theorem wilsonVariance_smoothedMarginalRankWitness_le_one
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) :
    wilsonVariance N L β (smoothedMarginalRankWitness N L β ε Y) ≤ 1 := by
  let μ := configHaar N L
  let Z := partitionFunction N L β
  have hZ_pos : 0 < Z := partitionFunction_pos N L β
  have hZ3_pos : 0 < Z ^ 3 := pow_pos hZ_pos 3
  have hmean := wilsonExpectation_smoothedMarginalRankWitness_eq_zero β ε hY
  let hInt (U : GaugeConfig N L) : ℝ :=
    ∫ U' : GaugeConfig N L, smoothRankKernel ε (Y U - Y U') * boltzmannWeight β U' ∂μ
  have hhInt_cont : Continuous hInt := continuous_unnormalizedRankIntegral_m55 β hε hY
  let Ψ (U₁ U₂ U₃ : GaugeConfig N L) : ℝ :=
    smoothRankKernel ε (Y U₁ - Y U₂) * smoothRankKernel ε (Y U₁ - Y U₃) *
      boltzmannWeight β U₁ * boltzmannWeight β U₂ * boltzmannWeight β U₃
  have hΨ_fac : ∀ U₁ U₂ : GaugeConfig N L,
      (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) =
        (smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₁ * boltzmannWeight β U₂) *
          hInt U₁ := by
    intro U₁ U₂
    dsimp only [Ψ, hInt]
    have h1 : ∀ U₃ : GaugeConfig N L,
        smoothRankKernel ε (Y U₁ - Y U₂) * smoothRankKernel ε (Y U₁ - Y U₃) *
          boltzmannWeight β U₁ * boltzmannWeight β U₂ * boltzmannWeight β U₃ =
        (smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₁ * boltzmannWeight β U₂) *
          (smoothRankKernel ε (Y U₁ - Y U₃) * boltzmannWeight β U₃) := by
      intro _; ring
    rw [funext h1, integral_const_mul]
  -- Cyclic permutation step `(a, b, c) ↦ (c, a, b)` via two binary Fubini swaps!
  have hcyclic :
      ∀ (Ξ : GaugeConfig N L → GaugeConfig N L → GaugeConfig N L → ℝ),
        Continuous (fun p : GaugeConfig N L × GaugeConfig N L => ∫ U₃, Ξ p.1 p.2 U₃ ∂μ) →
        (∀ U₁, Continuous (fun p : GaugeConfig N L × GaugeConfig N L => Ξ p.1 U₁ p.2)) →
        (∫ U₁, (∫ U₂, (∫ U₃, Ξ U₁ U₂ U₃ ∂μ) ∂μ) ∂μ) =
          ∫ U₁, (∫ U₂, (∫ U₃, Ξ U₃ U₁ U₂ ∂μ) ∂μ) ∂μ := by
    intro Ξ hG hinner_c
    calc
      (∫ U₁, (∫ U₂, (∫ U₃, Ξ U₁ U₂ U₃ ∂μ) ∂μ) ∂μ)
          = ∫ U₁, (∫ U₂, (∫ U₃, Ξ U₂ U₁ U₃ ∂μ) ∂μ) ∂μ :=
        integral_double_swap_m55 (fun U₁ U₂ => ∫ U₃, Ξ U₁ U₂ U₃ ∂μ) hG
      _ = ∫ U₁, (∫ U₂, (∫ U₃, Ξ U₃ U₁ U₂ ∂μ) ∂μ) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U₁ => ?_)
        dsimp only [μ]
        exact integral_double_swap_m55 (fun U₂ U₃ => Ξ U₂ U₁ U₃) (hinner_c U₁)
  have hG1_cont :
      Continuous (fun p : GaugeConfig N L × GaugeConfig N L => ∫ U₃, Ψ p.1 p.2 U₃ ∂μ) := by
    have hfn : (fun p : GaugeConfig N L × GaugeConfig N L => ∫ U₃, Ψ p.1 p.2 U₃ ∂μ) =
        fun p =>
          (smoothRankKernel ε (Y p.1 - Y p.2) * boltzmannWeight β p.1 * boltzmannWeight β p.2) *
            hInt p.1 := by
      funext p; exact hΨ_fac p.1 p.2
    rw [hfn]
    have hK : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
        smoothRankKernel ε (Y p.1 - Y p.2)) :=
      (continuous_smoothRankKernel_pair ε).comp
        ((hY.comp continuous_fst).prodMk (hY.comp continuous_snd))
    exact (((hK.mul ((continuous_boltzmannWeight β).comp continuous_fst)).mul
      ((continuous_boltzmannWeight β).comp continuous_snd)).mul (hhInt_cont.comp continuous_fst))
  have hinner1 : ∀ U₁, Continuous (fun p : GaugeConfig N L × GaugeConfig N L => Ψ p.1 U₁ p.2) := by
    intro U₁
    dsimp only [Ψ]
    have hK1 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
        smoothRankKernel ε (Y p.1 - Y U₁)) :=
      (continuous_smoothRankKernel_pair ε).comp ((hY.comp continuous_fst).prodMk continuous_const)
    have hK2 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
        smoothRankKernel ε (Y p.1 - Y p.2)) :=
      (continuous_smoothRankKernel_pair ε).comp
        ((hY.comp continuous_fst).prodMk (hY.comp continuous_snd))
    exact ((((hK1.mul hK2).mul ((continuous_boltzmannWeight β).comp continuous_fst)).mul
      continuous_const).mul ((continuous_boltzmannWeight β).comp continuous_snd))
  have hcyc1 :
      (∫ U₁, (∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) ∂μ) =
        ∫ U₁, (∫ U₂, (∫ U₃, Ψ U₃ U₁ U₂ ∂μ) ∂μ) ∂μ :=
    hcyclic Ψ hG1_cont hinner1
  have hΨ_sym23 : ∀ A B C : GaugeConfig N L, Ψ A B C = Ψ A C B := by
    intro A B C; dsimp only [Ψ]; ring
  have hcyc3 :
      (∫ U₁, (∫ U₂, (∫ U₃, Ψ U₂ U₃ U₁ ∂μ) ∂μ) ∂μ) =
        ∫ U₁, (∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) ∂μ := by
    refine hcyclic (fun A B C => Ψ B C A) ?_ ?_
    · have hfn : (fun p : GaugeConfig N L × GaugeConfig N L => ∫ U₃, Ψ p.2 U₃ p.1 ∂μ) =
          fun p =>
            (smoothRankKernel ε (Y p.2 - Y p.1) * boltzmannWeight β p.2 * boltzmannWeight β p.1) *
              hInt p.2 := by
        funext p
        have heq : (fun U₃ => Ψ p.2 U₃ p.1) = fun U₃ => Ψ p.2 p.1 U₃ :=
          funext fun U₃ => hΨ_sym23 p.2 U₃ p.1
        rw [heq, hΨ_fac p.2 p.1]
      rw [hfn]
      have hK : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
          smoothRankKernel ε (Y p.2 - Y p.1)) :=
        (continuous_smoothRankKernel_pair ε).comp
          ((hY.comp continuous_snd).prodMk (hY.comp continuous_fst))
      exact (((hK.mul ((continuous_boltzmannWeight β).comp continuous_snd)).mul
        ((continuous_boltzmannWeight β).comp continuous_fst)).mul (hhInt_cont.comp continuous_snd))
    · intro U₁
      dsimp only [Ψ]
      have hK1 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
          smoothRankKernel ε (Y U₁ - Y p.2)) :=
        (continuous_smoothRankKernel_pair ε).comp
          (continuous_const.prodMk (hY.comp continuous_snd))
      have hK2 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
          smoothRankKernel ε (Y U₁ - Y p.1)) :=
        (continuous_smoothRankKernel_pair ε).comp
          (continuous_const.prodMk (hY.comp continuous_fst))
      exact ((((hK1.mul hK2).mul continuous_const).mul
        ((continuous_boltzmannWeight β).comp continuous_snd)).mul
        ((continuous_boltzmannWeight β).comp continuous_fst))
  -- Combine all 3 cyclic copies: `3 * I ≤ Z^3`!
  have h3I_le :
      3 * (∫ U₁, (∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) ∂μ) ≤ Z ^ 3 := by
    have hsum3 :
        3 * (∫ U₁, (∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) ∂μ) =
          (∫ U₁, (∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) ∂μ) +
            (∫ U₁, (∫ U₂, (∫ U₃, Ψ U₂ U₃ U₁ ∂μ) ∂μ) ∂μ) +
            (∫ U₁, (∫ U₂, (∫ U₃, Ψ U₃ U₁ U₂ ∂μ) ∂μ) ∂μ) := by
      linarith [hcyc1, hcyc3]
    have hbw_int : Integrable (boltzmannWeight (N := N) (L := L) β) μ :=
      (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    -- Bound the sum of the 3 outer functions `U₁ ↦ ...`? Even simpler: combine the 3 integrals at each level!
    have hU3_cont1 : ∀ U₁ U₂, Continuous (fun U₃ => Ψ U₁ U₂ U₃) := fun U₁ U₂ => by
      dsimp only [Ψ]
      have hK : Continuous (fun U₃ => smoothRankKernel ε (Y U₁ - Y U₃)) :=
        (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)
      exact ((((continuous_const.mul hK).mul continuous_const).mul continuous_const).mul
        (continuous_boltzmannWeight β))
    have hU3_cont2 : ∀ U₁ U₂, Continuous (fun U₃ => Ψ U₂ U₃ U₁) := fun U₁ U₂ => by
      have heq : (fun U₃ => Ψ U₂ U₃ U₁) = fun U₃ => Ψ U₂ U₁ U₃ :=
        funext fun U₃ => hΨ_sym23 U₂ U₃ U₁
      rw [heq]; exact hU3_cont1 U₂ U₁
    have hU3_cont3 : ∀ U₁ U₂, Continuous (fun U₃ => Ψ U₃ U₁ U₂) := fun U₁ U₂ => by
      dsimp only [Ψ]
      have hK1 : Continuous (fun U₃ => smoothRankKernel ε (Y U₃ - Y U₁)) :=
        (continuous_smoothRankKernel_pair ε).comp (hY.prodMk continuous_const)
      have hK2 : Continuous (fun U₃ => smoothRankKernel ε (Y U₃ - Y U₂)) :=
        (continuous_smoothRankKernel_pair ε).comp (hY.prodMk continuous_const)
      exact ((((hK1.mul hK2).mul (continuous_boltzmannWeight β)).mul continuous_const).mul
        continuous_const)
    have hinner_le : ∀ U₁ U₂ : GaugeConfig N L,
        (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) + (∫ U₃, Ψ U₂ U₃ U₁ ∂μ) + (∫ U₃, Ψ U₃ U₁ U₂ ∂μ) ≤
          boltzmannWeight β U₁ * boltzmannWeight β U₂ * Z := by
      intro U₁ U₂
      have hi1 : Integrable (fun U₃ => Ψ U₁ U₂ U₃) μ :=
        (hU3_cont1 U₁ U₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun U₃ => Ψ U₂ U₃ U₁) μ :=
        (hU3_cont2 U₁ U₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun U₃ => Ψ U₃ U₁ U₂) μ :=
        (hU3_cont3 U₁ U₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hu12 := integral_add hi1 hi2
      have hu123 := integral_add (hi1.add hi2) hi3
      dsimp only [Pi.add_apply] at hu12 hu123
      rw [← hu12, ← hu123]
      have hrhs_eq :
          boltzmannWeight β U₁ * boltzmannWeight β U₂ * Z =
            ∫ U₃, (boltzmannWeight β U₁ * boltzmannWeight β U₂) * boltzmannWeight β U₃ ∂μ := by
        dsimp only [Z, partitionFunction]
        rw [integral_const_mul]
      rw [hrhs_eq]
      refine integral_mono ((hi1.add hi2).add hi3)
        (hbw_int.const_mul (boltzmannWeight β U₁ * boltzmannWeight β U₂)) fun U₃ => ?_
      dsimp only [Ψ]
      have htri := smoothRankKernel_cyclic_triple_le_one hε (Y U₁) (Y U₂) (Y U₃)
      have hwpos : 0 < boltzmannWeight β U₁ * boltzmannWeight β U₂ * boltzmannWeight β U₃ :=
        mul_pos (mul_pos (boltzmannWeight_pos β U₁) (boltzmannWeight_pos β U₂))
          (boltzmannWeight_pos β U₃)
      have hfac :
          (smoothRankKernel ε (Y U₁ - Y U₂) * smoothRankKernel ε (Y U₁ - Y U₃) *
              boltzmannWeight β U₁ * boltzmannWeight β U₂ * boltzmannWeight β U₃ +
            smoothRankKernel ε (Y U₂ - Y U₃) * smoothRankKernel ε (Y U₂ - Y U₁) *
              boltzmannWeight β U₂ * boltzmannWeight β U₃ * boltzmannWeight β U₁) +
            smoothRankKernel ε (Y U₃ - Y U₁) * smoothRankKernel ε (Y U₃ - Y U₂) *
              boltzmannWeight β U₃ * boltzmannWeight β U₁ * boltzmannWeight β U₂ =
          (smoothRankKernel ε (Y U₁ - Y U₂) * smoothRankKernel ε (Y U₁ - Y U₃) +
            smoothRankKernel ε (Y U₂ - Y U₁) * smoothRankKernel ε (Y U₂ - Y U₃) +
            smoothRankKernel ε (Y U₃ - Y U₁) * smoothRankKernel ε (Y U₃ - Y U₂)) *
            (boltzmannWeight β U₁ * boltzmannWeight β U₂ * boltzmannWeight β U₃) := by
        ring
      change _ ≤ _
      rw [hfac]
      calc
        (smoothRankKernel ε (Y U₁ - Y U₂) * smoothRankKernel ε (Y U₁ - Y U₃) +
            smoothRankKernel ε (Y U₂ - Y U₁) * smoothRankKernel ε (Y U₂ - Y U₃) +
            smoothRankKernel ε (Y U₃ - Y U₁) * smoothRankKernel ε (Y U₃ - Y U₂)) *
            (boltzmannWeight β U₁ * boltzmannWeight β U₂ * boltzmannWeight β U₃)
            ≤ 1 * (boltzmannWeight β U₁ * boltzmannWeight β U₂ * boltzmannWeight β U₃) :=
          mul_le_mul_of_nonneg_right htri (le_of_lt hwpos)
        _ = (boltzmannWeight β U₁ * boltzmannWeight β U₂) * boltzmannWeight β U₃ := by ring
    -- Integrate `hinner_le` over `U₂` and `U₁`!
    have hU2_c1 : ∀ U₁, Continuous (fun U₂ => ∫ U₃, Ψ U₁ U₂ U₃ ∂μ) := fun U₁ =>
      hG1_cont.comp (continuous_const.prodMk continuous_id)
    have hU2_c2 : ∀ U₁, Continuous (fun U₂ => ∫ U₃, Ψ U₂ U₃ U₁ ∂μ) := fun U₁ => by
      have hfn : (fun U₂ => ∫ U₃, Ψ U₂ U₃ U₁ ∂μ) =
          fun U₂ => (smoothRankKernel ε (Y U₂ - Y U₁) * boltzmannWeight β U₂ *
            boltzmannWeight β U₁) * hInt U₂ := by
        funext U₂
        have heq : (fun U₃ => Ψ U₂ U₃ U₁) = fun U₃ => Ψ U₂ U₁ U₃ :=
          funext fun U₃ => hΨ_sym23 U₂ U₃ U₁
        rw [heq, hΨ_fac U₂ U₁]
      rw [hfn]
      have hK : Continuous (fun U₂ => smoothRankKernel ε (Y U₂ - Y U₁)) :=
        (continuous_smoothRankKernel_pair ε).comp (hY.prodMk continuous_const)
      exact (((hK.mul (continuous_boltzmannWeight β)).mul continuous_const).mul hhInt_cont)
    have hmid_le : ∀ U₁ : GaugeConfig N L,
        (∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) +
          (∫ U₂, (∫ U₃, Ψ U₂ U₃ U₁ ∂μ) ∂μ) +
          (∫ U₂, (∫ U₃, Ψ U₃ U₁ U₂ ∂μ) ∂μ) ≤
        boltzmannWeight β U₁ * Z ^ 2 := by
      intro U₁
      have hi1 : Integrable (fun U₂ => ∫ U₃, Ψ U₁ U₂ U₃ ∂μ) μ :=
        (hU2_c1 U₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun U₂ => ∫ U₃, Ψ U₂ U₃ U₁ ∂μ) μ :=
        (hU2_c2 U₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun U₂ => ∫ U₃, Ψ U₃ U₁ U₂ ∂μ) μ := by
        have hc : Continuous (fun p : GaugeConfig N L × GaugeConfig N L => Ψ p.2 U₁ p.1) := by
          dsimp only [Ψ]
          have hk1 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
              smoothRankKernel ε (Y p.2 - Y U₁)) :=
            (continuous_smoothRankKernel_pair ε).comp
              ((hY.comp continuous_snd).prodMk continuous_const)
          have hk2 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
              smoothRankKernel ε (Y p.2 - Y p.1)) :=
            (continuous_smoothRankKernel_pair ε).comp
              ((hY.comp continuous_snd).prodMk (hY.comp continuous_fst))
          exact ((((hk1.mul hk2).mul ((continuous_boltzmannWeight β).comp continuous_snd)).mul
            continuous_const).mul ((continuous_boltzmannWeight β).comp continuous_fst))
        have hp : Integrable (fun p : GaugeConfig N L × GaugeConfig N L => Ψ p.2 U₁ p.1)
            (μ.prod μ) :=
          hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        exact hp.integral_prod_left
      have hi12 := integral_add hi1 hi2
      have hi123 := integral_add (hi1.add hi2) hi3
      dsimp only [Pi.add_apply] at hi12 hi123
      rw [← hi12, ← hi123]
      have hrhs : boltzmannWeight β U₁ * Z ^ 2 =
          ∫ U₂, boltzmannWeight β U₁ * boltzmannWeight β U₂ * Z ∂μ := by
        have h1 : ∀ U₂ : GaugeConfig N L, boltzmannWeight β U₁ * boltzmannWeight β U₂ * Z =
            (boltzmannWeight β U₁ * Z) * boltzmannWeight β U₂ := fun _ => by ring
        rw [funext h1, integral_const_mul]
        dsimp only [Z, partitionFunction]; ring
      rw [hrhs]
      exact integral_mono ((hi1.add hi2).add hi3)
        ((hbw_int.const_mul (boltzmannWeight β U₁)).mul_const Z) (hinner_le U₁)
    have hf1_int : Integrable (fun U₁ => ∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) μ := by
      have hp : Integrable (fun p : GaugeConfig N L × GaugeConfig N L => ∫ U₃, Ψ p.1 p.2 U₃ ∂μ)
          (μ.prod μ) :=
        hG1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact hp.integral_prod_left
    have hf2_int : Integrable (fun U₁ => ∫ U₂, (∫ U₃, Ψ U₂ U₃ U₁ ∂μ) ∂μ) μ := by
      have hfn : (fun p : GaugeConfig N L × GaugeConfig N L => ∫ U₃, Ψ p.2 U₃ p.1 ∂μ) =
          fun p => (smoothRankKernel ε (Y p.2 - Y p.1) * boltzmannWeight β p.2 *
            boltzmannWeight β p.1) * hInt p.2 := by
        funext p
        have heq : (fun U₃ => Ψ p.2 U₃ p.1) = fun U₃ => Ψ p.2 p.1 U₃ :=
          funext fun U₃ => hΨ_sym23 p.2 U₃ p.1
        rw [heq, hΨ_fac p.2 p.1]
      have hG2 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L => ∫ U₃, Ψ p.2 U₃ p.1 ∂μ) := by
        rw [hfn]
        have hK : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
            smoothRankKernel ε (Y p.2 - Y p.1)) :=
          (continuous_smoothRankKernel_pair ε).comp
            ((hY.comp continuous_snd).prodMk (hY.comp continuous_fst))
        exact (((hK.mul ((continuous_boltzmannWeight β).comp continuous_snd)).mul
          ((continuous_boltzmannWeight β).comp continuous_fst)).mul (hhInt_cont.comp continuous_snd))
      have hp2 : Integrable (fun p : GaugeConfig N L × GaugeConfig N L => ∫ U₃, Ψ p.2 U₃ p.1 ∂μ)
          (μ.prod μ) :=
        hG2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact hp2.integral_prod_left
    have hf3_int : Integrable (fun U₁ => ∫ U₂, (∫ U₃, Ψ U₃ U₁ U₂ ∂μ) ∂μ) μ := by
      -- Notice `∫ U₂, (∫ U₃, Ψ U₃ U₁ U₂ ∂μ) ∂μ = ∫ U₃, (∫ U₂, Ψ U₃ U₁ U₂ ∂μ) ∂μ` by `integral_double_swap_m55`,
      -- and `∫ U₂, Ψ U₃ U₁ U₂ ∂μ = K(Y₃ - Y₁) w₃ w₁ hInt U₃`!
      have heq3 : ∀ U₁,
          (∫ U₂, (∫ U₃, Ψ U₃ U₁ U₂ ∂μ) ∂μ) =
            ∫ U₃, (smoothRankKernel ε (Y U₃ - Y U₁) * boltzmannWeight β U₃ *
              boltzmannWeight β U₁) * hInt U₃ ∂μ := by
        intro U₁
        have hc : Continuous (fun p : GaugeConfig N L × GaugeConfig N L => Ψ p.2 U₁ p.1) := by
          dsimp only [Ψ]
          have hk1 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
              smoothRankKernel ε (Y p.2 - Y U₁)) :=
            (continuous_smoothRankKernel_pair ε).comp
              ((hY.comp continuous_snd).prodMk continuous_const)
          have hk2 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
              smoothRankKernel ε (Y p.2 - Y p.1)) :=
            (continuous_smoothRankKernel_pair ε).comp
              ((hY.comp continuous_snd).prodMk (hY.comp continuous_fst))
          exact ((((hk1.mul hk2).mul ((continuous_boltzmannWeight β).comp continuous_snd)).mul
            continuous_const).mul ((continuous_boltzmannWeight β).comp continuous_fst))
        calc
          (∫ U₂, (∫ U₃, Ψ U₃ U₁ U₂ ∂μ) ∂μ)
              = ∫ U₃, (∫ U₂, Ψ U₃ U₁ U₂ ∂μ) ∂μ :=
            integral_double_swap_m55 (fun U₂ U₃ => Ψ U₃ U₁ U₂) hc
          _ = ∫ U₃, (smoothRankKernel ε (Y U₃ - Y U₁) * boltzmannWeight β U₃ *
                boltzmannWeight β U₁) * hInt U₃ ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun U₃ => hΨ_fac U₃ U₁)
      rw [funext heq3]
      have hG3 : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
          (smoothRankKernel ε (Y p.2 - Y p.1) * boltzmannWeight β p.2 *
            boltzmannWeight β p.1) * hInt p.2) := by
        have hK : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
            smoothRankKernel ε (Y p.2 - Y p.1)) :=
          (continuous_smoothRankKernel_pair ε).comp
            ((hY.comp continuous_snd).prodMk (hY.comp continuous_fst))
        exact (((hK.mul ((continuous_boltzmannWeight β).comp continuous_snd)).mul
          ((continuous_boltzmannWeight β).comp continuous_fst)).mul (hhInt_cont.comp continuous_snd))
      have hp3 : Integrable
          (fun p : GaugeConfig N L × GaugeConfig N L =>
            (smoothRankKernel ε (Y p.2 - Y p.1) * boltzmannWeight β p.2 *
              boltzmannWeight β p.1) * hInt p.2)
          (μ.prod μ) :=
        hG3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact hp3.integral_prod_left
    have hadd12 := integral_add hf1_int hf2_int
    have hadd123 := integral_add (hf1_int.add hf2_int) hf3_int
    dsimp only [Pi.add_apply] at hadd12 hadd123
    rw [hsum3, ← hadd12, ← hadd123]
    have hZ3_eq : Z ^ 3 = ∫ U₁, boltzmannWeight β U₁ * Z ^ 2 ∂μ := by
      rw [integral_mul_const]; dsimp only [Z, partitionFunction]; ring
    rw [hZ3_eq]
    exact integral_mono ((hf1_int.add hf2_int).add hf3_int) (hbw_int.mul_const (Z ^ 2)) hmid_le
  -- Relate `wilsonVariance N L β F_ε` directly to `(3 * ∫∫∫ Ψ) / Z^3`!
  unfold wilsonVariance
  rw [hmean]
  simp only [sub_zero]
  unfold wilsonExpectation smoothedMarginalRankWitness
  have hvar_eq :
      (∫ U₁,
          ((Real.sqrt 3 *
            ((∫ U₂, smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂ ∂μ) / Z)) ^ 2) *
            boltzmannWeight β U₁ ∂μ) / Z =
        (3 * (∫ U₁, (∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) ∂μ)) / (Z ^ 3) := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpt : ∀ U₁ : GaugeConfig N L,
        ((Real.sqrt 3 *
          ((∫ U₂, smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂ ∂μ) / Z)) ^ 2) *
            boltzmannWeight β U₁ =
        (3 / (Z ^ 2)) * (∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) := by
      intro U₁
      have hdouble :
          (hInt U₁) ^ 2 * boltzmannWeight β U₁ = ∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ := by
        rw [funext (hΨ_fac U₁), integral_mul_const]
        have h1 : ∀ U₂ : GaugeConfig N L,
            smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₁ * boltzmannWeight β U₂ =
              boltzmannWeight β U₁ * (smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂) :=
          fun _ => by ring
        rw [funext h1, integral_const_mul]
        dsimp only [hInt]
        ring
      calc
        ((Real.sqrt 3 * (hInt U₁ / Z)) ^ 2) * boltzmannWeight β U₁
            = ((Real.sqrt 3) ^ 2 / (Z ^ 2)) * ((hInt U₁) ^ 2 * boltzmannWeight β U₁) := by ring
        _ = (3 / (Z ^ 2)) * (∫ U₂, (∫ U₃, Ψ U₁ U₂ U₃ ∂μ) ∂μ) := by rw [hsq3, hdouble]
    change (∫ U₁, ((Real.sqrt 3 * (hInt U₁ / Z)) ^ 2) * boltzmannWeight β U₁ ∂μ) / Z = _
    rw [funext hpt, integral_const_mul]
    dsimp only [Z]
    ring
  change (∫ U₁,
      ((Real.sqrt 3 *
        ((∫ U₂, smoothRankKernel ε (Y U₁ - Y U₂) * boltzmannWeight β U₂ ∂μ) / Z)) ^ 2) *
        boltzmannWeight β U₁ ∂μ) / Z ≤ 1
  rw [hvar_eq, div_le_one hZ3_pos]
  exact h3I_le

/-- **Concrete End-to-End Two-Scale Continuum OS Mass-Gap Bridge Driven by Multi-Step Open-Box
`SU(N)` Lie-Group Wilson Flow & Smoothed Marginal-Rank Witnesses (`Z ≡ 1`)**:
For any sequence of positive-window open boxes `(B_int_seq k α, B_plaq_seq k α, p₀_seq k α)` in
`IsClosedPosHalfLink (2 * mseq k)`, flow step counts `Sseq k α : ℕ`, step sizes `dtseq k α : ℝ`,
and smoothing widths `εseq k α > 0`:
defining `Fseq k α := smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α)
  (openBoxFlowPlaquetteDefect hN (B_int_seq k α) (B_plaq_seq k α) (dtseq k α) (Sseq k α) (p₀_seq k α))`,
**both** `IsMultiTimePosWindowObservable (2 * mseq k) (Fseq k α)` and
`wilsonVariance N (Lseq k) (βseq k) (Fseq k α) ≤ 1` hold **unconditionally for every `k` and `α`**,
yielding a non-trivial continuum OS Hilbert space with two-sided physical mass gap
`0 < (-ln q₀) / d_blk ≤ m_gap ≤ (-ln c₀) / δ` from `(J)_{d_blk}` and
`c₀ ≤ osCorrelator N (Lseq k) (βseq k) (Fseq k α₀) (mseq k)`. -/
theorem exists_continuum_osQuotient_twoSidedMassGap_of_openBoxFlow_smoothedRank
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk γ c₀ : ℝ} {Δ : ℕ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hΔ : 1 ≤ Δ) (hγ : 0 < γ) (hc₀_pos : 0 < c₀) (hc₀_le1 : c₀ ≤ 1)
    {ι : Type*} [Fintype ι] (α₀ : ι)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_detect : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k)
          (1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))))
    (B_int_seq : ∀ k, ι → Finset (Link4D (Lseq k)))
    (B_plaq_seq : ∀ k, ι → Finset (Plaquette4D (Lseq k)))
    (hB_plaq : ∀ k α, ∀ p ∈ B_plaq_seq k α, ∀ e ∈ boundaryFinset p,
      IsClosedPosHalfLink (2 * mseq k) e)
    (dtseq : ℕ → ι → ℝ)
    (Sseq : ℕ → ι → ℕ)
    (p₀_seq : ∀ k, ι → Plaquette4D (Lseq k))
    (hp₀ : ∀ k α, ∀ e ∈ boundaryFinset (p₀_seq k α),
      IsClosedPosHalfLink (2 * mseq k) e)
    (εseq : ℕ → ι → ℝ) (hε_pos : ∀ k α, 0 < εseq k α)
    (hU_witness : ∀ᶠ k in atTop,
      c₀ ≤ osCorrelator N (Lseq k) (βseq k)
        (smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α₀)
          (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
            (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)))
        (mseq k)) :
    let Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ := fun k α =>
      smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α)
        (openBoxFlowPlaquetteDefect hN (B_int_seq k α) (B_plaq_seq k α)
          (dtseq k α) (Sseq k α) (p₀_seq k α))
    let q₀ : ℝ := 1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))
    ∃ (φ : ℕ → ℕ) (Γ : ι → ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α' γ' : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α' γ' n| ≤ B),
      StrictMono φ ∧
      0 < (-Real.log q₀) / d_blk ∧
      (∀ (α' γ' : ι) (n : ℕ),
        Tendsto
          (fun j =>
            osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
              (Fseq (φ j) α') (Fseq (φ j) γ') (n * mseq (φ j)))
          atTop (nhds (Γ α' γ' n))) ∧
      c₀ ^ 2 ≤ Γ α₀ α₀ 0 ∧
      Γ α₀ α₀ 0 ≤ 1 ∧
      c₀ ≤ Γ α₀ α₀ 1 ∧
      osChannelClass hΓ α₀ ≠ 0 ∧
      Γ α₀ α₀ 0 * Real.exp (-((-Real.log c₀) / δ) * δ) ≤ Γ α₀ α₀ 1 ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ *
            Real.exp (-2 * ((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) := by
  let Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ := fun k α =>
    smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α)
      (openBoxFlowPlaquetteDefect hN (B_int_seq k α) (B_plaq_seq k α)
        (dtseq k α) (Sseq k α) (p₀_seq k α))
  have hY_pos : ∀ k α, IsMultiTimePosWindowObservable (2 * mseq k)
      (openBoxFlowPlaquetteDefect (N := N) hN (B_int_seq k α) (B_plaq_seq k α)
        (dtseq k α) (Sseq k α) (p₀_seq k α)) :=
    fun k α => isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect hN
      (B_int_seq k α) (B_plaq_seq k α) (hB_plaq k α) (dtseq k α) (Sseq k α) (p₀_seq k α)
      (hp₀ k α)
  have hF_pos : ∀ k α, IsMultiTimePosWindowObservable (2 * mseq k) (Fseq k α) :=
    fun k α => isMultiTimePosWindowObservable_smoothedMarginalRankWitness
      (βseq k) (hε_pos k α) (hY_pos k α)
  have hvar : ∀ᶠ k in atTop, ∀ α : ι,
      wilsonVariance N (Lseq k) (βseq k) (Fseq k α) ≤ 1 :=
    Filter.Eventually.of_forall fun k α =>
      wilsonVariance_smoothedMarginalRankWitness_le_one (βseq k) (hε_pos k α)
        (hY_pos k α).continuous
  exact exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness
    hN hΛ hδ hd hΔ hγ hc₀_pos hc₀_le1 α₀ Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    hmacro_detect Fseq hF_pos hvar hU_witness

end TruthMines.YangMills4DMassGap
