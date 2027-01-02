module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Period
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Spectrum

/-!
# Variational Relative-Entropy & Subgrid-Disseminated Peierls Equivalence, Proportional-Torus `ThermalTransfer` Mass-Gap Bridge, Linear-`|Γ|` Electric–Magnetic Doubling Growth, and 4D `Lattice4DWilson` Curl Incidence Trace Dichotomy

Machine-checked Lean 4 theorems and counterexamples across Pieces 1a, 1b, 2b, Stage 2, and the
continuum Osterwalder–Schrader thermal bridge of the 4D Yang–Mills existence and mass-gap program,
grounded directly in `Lattice4DWilson` (`Site4D`, `Link4D`, `Plaquette4D`, `shiftSite`) and
`ThermalTransfer` (`TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Spectrum`):

1. **Section 1 (Donsker–Varadhan Gibbs Variational Identity, Necessary-and-Sufficient Peierls ↔
   Relative-Entropy Equivalence, Dyadic `2^k`-Subgrid Hölder Dissemination, Ancestral Puncture
   Proliferation, and Radius-1 Stencil Ceiling — `Piece 1a`)**:
   - `donsker_varadhan_gibbs_variational_identity_and_conditioned_kl`
   - `subgrid_dyadic_holder_dissemination_and_peierls_kl_iff`
   - `ancestral_puncture_proliferation_vs_cone_contraction_and_radius1_stencil_ceiling`

2. **Section 2 (Refutation of Fixed-Radius `UniformPhysicalBoxEntry` on Diverging Spatial Volumes
   & Direct Proportional-Torus / Isotropic-Cube Bridges to `ThermalTransfer.physical_gap_of_purity`
   — `ContinuumMasterBridge` / `Theorem 87A`)**:
   - `fixed_radius_box_entry_bessel_frame_and_multicell_obstruction`
   - `proportional_growing_torus_two_box_bridge_to_physical_gap_of_purity`
   - `polynomial_volume_isotropic_cube_sharp_mass_gap_recovery`

3. **Section 3 (Quasiconcave Secant + AM-GM Linear-`|Γ|` Electric–Magnetic Doubling Growth `> 3 q`,
   All-`q` Nonnegative Witten–Dyon Counterexamples, and `2×`-Sharpened KP–Cauchy Polymer
   Differentiation + Iso-Coupling Path Compensation — `Stage 2` & `Piece 1b`)**:
   - `quasiconcave_secant_amgm_linear_center_order_doubling_growth`
   - `all_q_nonnegative_witten_dyon_counterexample_and_fourier_sign_violation`
   - `kp_cauchy_2x_polymer_derivative_and_iso_coupling_bowoff_repair`

4. **Section 4 (Exact 4D `Lattice4DWilson` Plaquette–Link Curl Incidence Degrees, `216 L⁴` vs.
   `240 · 2⁴` Squared-Gram Trace Dichotomy, and Non-Perturbative Bochner–Witten Specific-Heat &
   Coexistence Score-Variance Locking — `Piece 2b` & `Component 7`)**:
   - `lattice4d_plaquette_link_incidence_degrees`
   - `lattice4d_curl_squared_gram_trace_dichotomy_216_vs_240`
   - `bochner_witten_specific_heat_and_coexistence_score_variance_locking`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.RelativeEntropyPeierlsAndLinearCenterDoubling

open Filter Set Finset
open scoped BigOperators Topology NNReal InnerProductSpace
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

/-! ## Section 0: Degree-6 Rational Exponential Sandwich Helper -/

/-- Degree-6 Taylor polynomial `∑_{k=0}^6 x^k / k!` for `exp x`. -/
noncomputable def expPoly6 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720

private lemma exp_degree6_sandwich {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    expPoly6 x ≤ Real.exp x ∧ Real.exp x ≤ expPoly6 x + x ^ 7 / 4320 := by
  have h_lo : expPoly6 x ≤ Real.exp x := by
    let f : ℝ → ℝ := fun t => Real.exp (-t) * expPoly6 t
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt f (-Real.exp (-t) * (t ^ 6 / 720)) t := by
      intro t _
      unfold f expPoly6
      have hd1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hd2 : HasDerivAt (fun s : ℝ =>
          1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 720)
          (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) (0 + 1) t :=
          (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ 1 / 2) t :=
          (hasDerivAt_pow 2 t).div_const 2
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t :=
          (hasDerivAt_pow 3 t).div_const 6
        have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (4 * t ^ 3 / 24) t :=
          (hasDerivAt_pow 4 t).div_const 24
        have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 120) (5 * t ^ 4 / 120) t :=
          (hasDerivAt_pow 5 t).div_const 120
        have h6 : HasDerivAt (fun s : ℝ => s ^ 6 / 720) (6 * t ^ 5 / 720) t :=
          (hasDerivAt_pow 6 t).div_const 720
        convert (((((h1.add h2).add h3).add h4).add h5).add h6) using 1
        ring
      convert hd1.mul hd2 using 1
      ring
    have hanti : AntitoneOn f (Set.Icc 0 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hderiv t (interior_subset ht)).deriv]
        have he : 0 < Real.exp (-t) := Real.exp_pos (-t)
        have hp : 0 ≤ t ^ 6 / 720 := by positivity
        nlinarith
    have hfx : f x ≤ f 0 := hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hf0 : f 0 = 1 := by simp [f, expPoly6]
    rw [hf0] at hfx
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hmul := mul_le_mul_of_nonneg_left hfx (le_of_lt hexp_pos)
    have hcancel : Real.exp x * f x = expPoly6 x := by
      dsimp [f]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have h_hi : Real.exp x ≤ expPoly6 x + x ^ 7 / 4320 := by
    let g : ℝ → ℝ := fun t => Real.exp (-t) * (expPoly6 t + t ^ 7 / 4320)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt g (Real.exp (-t) * (t ^ 6 * (1 - t) / 4320)) t := by
      intro t _
      unfold g expPoly6
      have hd1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hd2 : HasDerivAt (fun s : ℝ =>
          1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 720 + s ^ 7 / 4320)
          (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + 7 * t ^ 6 / 4320) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) (0 + 1) t :=
          (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ 1 / 2) t :=
          (hasDerivAt_pow 2 t).div_const 2
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t :=
          (hasDerivAt_pow 3 t).div_const 6
        have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (4 * t ^ 3 / 24) t :=
          (hasDerivAt_pow 4 t).div_const 24
        have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 120) (5 * t ^ 4 / 120) t :=
          (hasDerivAt_pow 5 t).div_const 120
        have h6 : HasDerivAt (fun s : ℝ => s ^ 6 / 720) (6 * t ^ 5 / 720) t :=
          (hasDerivAt_pow 6 t).div_const 720
        have h7 : HasDerivAt (fun s : ℝ => s ^ 7 / 4320) (7 * t ^ 6 / 4320) t :=
          (hasDerivAt_pow 7 t).div_const 4320
        convert ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7) using 1
        ring
      convert hd1.mul hd2 using 1
      ring
    have hmono : MonotoneOn g (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc 0 x := interior_subset ht
        rw [(hderiv t ht_mem).deriv]
        have ht0 : 0 ≤ t := ht_mem.1
        have ht1 : t ≤ 1 := le_trans ht_mem.2 hx1
        have he : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos (-t))
        have hp : 0 ≤ t ^ 6 * (1 - t) / 4320 :=
          div_nonneg (mul_nonneg (pow_nonneg ht0 6) (by linarith)) (by norm_num)
        exact mul_nonneg he hp
    have hgx : g 0 ≤ g x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hg0 : g 0 = 1 := by simp [g, expPoly6]
    rw [hg0] at hgx
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hmul := mul_le_mul_of_nonneg_left hgx (le_of_lt hexp_pos)
    have hcancel : Real.exp x * g x = expPoly6 x + x ^ 7 / 4320 := by
      dsimp [g]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  exact ⟨h_lo, h_hi⟩

private lemma log_two_rational_bounds :
    (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (693148 / 1000000 : ℝ) := by
  have h1 := (exp_degree6_sandwich (x := (693147 / 2000000 : ℝ)) (by norm_num) (by norm_num)).2
  have h2 := (exp_degree6_sandwich (x := (693148 / 2000000 : ℝ)) (by norm_num) (by norm_num)).1
  have hexp_pos1 : 0 < Real.exp (693147 / 2000000 : ℝ) := Real.exp_pos _
  have hpoly1 : expPoly6 (693147 / 2000000 : ℝ) + (693147 / 2000000 : ℝ) ^ 7 / 4320 > 0 := by
    unfold expPoly6; norm_num
  have hsq1 : (Real.exp (693147 / 2000000 : ℝ)) ^ 2 < 2 := by
    have hle : (Real.exp (693147 / 2000000 : ℝ)) ^ 2 ≤
        (expPoly6 (693147 / 2000000 : ℝ) + (693147 / 2000000 : ℝ) ^ 7 / 4320) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hexp_pos1) h1 2
    have hnum : (expPoly6 (693147 / 2000000 : ℝ) + (693147 / 2000000 : ℝ) ^ 7 / 4320) ^ 2 < 2 := by
      unfold expPoly6; norm_num
    exact lt_of_le_of_lt hle hnum
  have hrew1 : (Real.exp (693147 / 2000000 : ℝ)) ^ 2 = Real.exp (693147 / 1000000 : ℝ) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hrew1] at hsq1
  have hpoly2 : 0 < expPoly6 (693148 / 2000000 : ℝ) := by unfold expPoly6; norm_num
  have hsq2 : (2 : ℝ) < (Real.exp (693148 / 2000000 : ℝ)) ^ 2 := by
    have hle : (expPoly6 (693148 / 2000000 : ℝ)) ^ 2 ≤ (Real.exp (693148 / 2000000 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hpoly2) h2 2
    have hnum : (2 : ℝ) < (expPoly6 (693148 / 2000000 : ℝ)) ^ 2 := by
      unfold expPoly6; norm_num
    exact lt_of_lt_of_le hnum hle
  have hrew2 : (Real.exp (693148 / 2000000 : ℝ)) ^ 2 = Real.exp (693148 / 1000000 : ℝ) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hrew2] at hsq2
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hsq1
    exact Real.exp_lt_exp.mp hsq1
  · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hsq2
    exact Real.exp_lt_exp.mp hsq2

/-! ## Section 1: Gibbs Variational Relative-Entropy & Subgrid-Disseminated Peierls Equivalence -/

/-- Finite-space Kullback–Leibler relative entropy `H(Q ‖ P) = ∑_ω Q(ω) log(Q(ω) / P(ω))`
with the standard `0 log 0 = 0` convention. -/
noncomputable def klDivergenceFinite {Ω : Type*} [Fintype Ω] (Q P : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, if Q ω = 0 then 0 else Q ω * Real.log (Q ω / P ω)

private lemma klDivergenceFinite_nonneg {Ω : Type*} [Fintype Ω] {Q P : Ω → ℝ}
    (hP_pos : ∀ ω, 0 < P ω) (hP_sum : ∑ ω : Ω, P ω = 1)
    (hQ_nn : ∀ ω, 0 ≤ Q ω) (hQ_sum : ∑ ω : Ω, Q ω = 1) :
    0 ≤ klDivergenceFinite Q P := by
  have hterm : ∀ ω : Ω, Q ω - P ω ≤ (if Q ω = 0 then 0 else Q ω * Real.log (Q ω / P ω)) := by
    intro ω
    by_cases hQ0 : Q ω = 0
    · simp only [hQ0, ↓reduceIte]
      linarith [hP_pos ω]
    · simp only [hQ0, ↓reduceIte]
      have hQ_pos : 0 < Q ω := lt_of_le_of_ne (hQ_nn ω) (Ne.symm hQ0)
      have hlog : Real.log (P ω / Q ω) ≤ P ω / Q ω - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hP_pos ω) hQ_pos)
      have hinv : Real.log (Q ω / P ω) = -Real.log (P ω / Q ω) := by
        rw [← Real.log_inv, inv_div]
      have hmul : Q ω * Real.log (P ω / Q ω) ≤ Q ω * (P ω / Q ω - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hQ_pos)
      have hexp : Q ω * (P ω / Q ω - 1) = P ω - Q ω := by
        field_simp [ne_of_gt hQ_pos]
      rw [hinv]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hterm ω)
  rw [Finset.sum_sub_distrib, hQ_sum, hP_sum, sub_self] at hsum
  exact hsum

/-- **Theorem 1 (Donsker–Varadhan Gibbs Variational Duality & Conditioned-Event KL Identity)**:
For any finite state/history space `Ω`, strictly positive reference probability measure `P`,
competing probability distribution `Q`, and observable `X : Ω → ℝ`:
1. `0 ≤ H(Q ‖ P)`;
2. `∀ t ∈ ℝ`, `t 𝔼_Q[X] - H(Q ‖ P) ≤ log 𝔼_P[exp(t X)]`;
3. Equality is attained at the tilted Gibbs distribution `Q_t(ω) = P(ω) exp(t X(ω)) / 𝔼_P[exp(t X)]`;
4. Conditioning `P` on any event `E ⊆ Ω` with `P(E) > 0` gives `H(P(· | E) ‖ P) = -log P(E)`. -/
public theorem donsker_varadhan_gibbs_variational_identity_and_conditioned_kl
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P Q X : Ω → ℝ)
    (hP_pos : ∀ ω, 0 < P ω) (hP_sum : ∑ ω : Ω, P ω = 1)
    (hQ_nn : ∀ ω, 0 ≤ Q ω) (hQ_sum : ∑ ω : Ω, Q ω = 1) :
    0 ≤ klDivergenceFinite Q P ∧
    (∀ t : ℝ,
      let Z_t := ∑ ω : Ω, P ω * Real.exp (t * X ω)
      let Q_t := fun ω : Ω => P ω * Real.exp (t * X ω) / Z_t
      0 < Z_t ∧
      t * (∑ ω : Ω, Q ω * X ω) - klDivergenceFinite Q P ≤ Real.log Z_t ∧
      (∀ ω, 0 < Q_t ω) ∧
      (∑ ω : Ω, Q_t ω = 1) ∧
      t * (∑ ω : Ω, Q_t ω * X ω) - klDivergenceFinite Q_t P = Real.log Z_t) ∧
    (∀ E : Finset Ω, 0 < ∑ ω ∈ E, P ω →
      let pE := ∑ ω ∈ E, P ω
      let Q_E := fun ω : Ω => if ω ∈ E then P ω / pE else 0
      (∀ ω, 0 ≤ Q_E ω) ∧
      (∑ ω : Ω, Q_E ω = 1) ∧
      klDivergenceFinite Q_E P = -Real.log pE) := by
  have h_nonempty : (Finset.univ : Finset Ω).Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro hempty
    have h0 : ∑ ω : Ω, P ω = 0 := by
      simp [hempty]
    linarith
  refine ⟨klDivergenceFinite_nonneg hP_pos hP_sum hQ_nn hQ_sum, ?_, ?_⟩
  · intro t
    dsimp only
    let Z_t := ∑ ω : Ω, P ω * Real.exp (t * X ω)
    let Q_t := fun ω : Ω => P ω * Real.exp (t * X ω) / Z_t
    rcases h_nonempty with ⟨ω₀, hω₀⟩
    have hZ_pos : 0 < Z_t := by
      have hterm0 : 0 < P ω₀ * Real.exp (t * X ω₀) := mul_pos (hP_pos ω₀) (Real.exp_pos _)
      have hle : P ω₀ * Real.exp (t * X ω₀) ≤ Z_t :=
        Finset.single_le_sum (f := fun ω => P ω * Real.exp (t * X ω))
          (fun ω _ => le_of_lt (mul_pos (hP_pos ω) (Real.exp_pos (t * X ω)))) hω₀
      exact lt_of_lt_of_le hterm0 hle
    have hQt_pos : ∀ ω, 0 < Q_t ω := fun ω => div_pos (mul_pos (hP_pos ω) (Real.exp_pos _)) hZ_pos
    have hQt_sum : ∑ ω : Ω, Q_t ω = 1 := by
      dsimp [Q_t]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hZ_pos)
    have h_kl_Qt : 0 ≤ klDivergenceFinite Q Q_t :=
      klDivergenceFinite_nonneg hQt_pos hQt_sum hQ_nn hQ_sum
    have h_decomp : ∀ R : Ω → ℝ, (∀ ω, 0 ≤ R ω) → (∑ ω : Ω, R ω = 1) →
        klDivergenceFinite R Q_t =
          klDivergenceFinite R P - t * (∑ ω : Ω, R ω * X ω) + Real.log Z_t := by
      intro R hR_nn hR_sum
      have hpt : ∀ ω : Ω,
          (if R ω = 0 then 0 else R ω * Real.log (R ω / Q_t ω)) =
            (if R ω = 0 then 0 else R ω * Real.log (R ω / P ω)) -
              t * (R ω * X ω) + R ω * Real.log Z_t := by
        intro ω
        by_cases hR0 : R ω = 0
        · simp [hR0]
        · simp only [hR0, ↓reduceIte]
          have hR_pos : 0 < R ω := lt_of_le_of_ne (hR_nn ω) (Ne.symm hR0)
          have hratio : R ω / Q_t ω = (R ω / P ω) * (Z_t / Real.exp (t * X ω)) := by
            dsimp [Q_t]
            field_simp [ne_of_gt (hP_pos ω), ne_of_gt hZ_pos, ne_of_gt (Real.exp_pos (t * X ω))]
          rw [hratio, Real.log_mul (ne_of_gt (div_pos hR_pos (hP_pos ω)))
            (ne_of_gt (div_pos hZ_pos (Real.exp_pos _))),
            Real.log_div (ne_of_gt hZ_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
          ring
      unfold klDivergenceFinite
      calc
        ∑ ω : Ω, (if R ω = 0 then 0 else R ω * Real.log (R ω / Q_t ω))
            = ∑ ω : Ω, ((if R ω = 0 then 0 else R ω * Real.log (R ω / P ω)) -
                t * (R ω * X ω) + R ω * Real.log Z_t) :=
              Finset.sum_congr rfl (fun ω _ => hpt ω)
        _ = (∑ ω : Ω, if R ω = 0 then 0 else R ω * Real.log (R ω / P ω)) -
              t * (∑ ω : Ω, R ω * X ω) + (∑ ω : Ω, R ω) * Real.log Z_t := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ ω : Ω, if R ω = 0 then 0 else R ω * Real.log (R ω / P ω)) -
              t * (∑ ω : Ω, R ω * X ω) + Real.log Z_t := by
              rw [hR_sum, one_mul]
    have hQ_eq := h_decomp Q hQ_nn hQ_sum
    have hQt_self : klDivergenceFinite Q_t Q_t = 0 := by
      unfold klDivergenceFinite
      apply Finset.sum_eq_zero
      intro ω _
      have hne : Q_t ω ≠ 0 := ne_of_gt (hQt_pos ω)
      simp [hne]
    have hQt_eq := h_decomp Q_t (fun ω => le_of_lt (hQt_pos ω)) hQt_sum
    refine ⟨hZ_pos, by linarith, hQt_pos, hQt_sum, by linarith⟩
  · intro E hpE
    dsimp only
    let pE := ∑ ω ∈ E, P ω
    let Q_E := fun ω : Ω => if ω ∈ E then P ω / pE else 0
    have hQE_nn : ∀ ω, 0 ≤ Q_E ω := by
      intro ω; dsimp [Q_E]
      split_ifs
      · exact le_of_lt (div_pos (hP_pos ω) hpE)
      · exact le_rfl
    have hQE_sum : ∑ ω : Ω, Q_E ω = 1 := by
      dsimp [Q_E]
      rw [← Finset.sum_filter]
      have hfilt : Finset.filter (fun ω => ω ∈ E) Finset.univ = E := by
        ext ω; simp
      rw [hfilt, ← Finset.sum_div]
      exact div_self (ne_of_gt hpE)
    have hQE_kl : klDivergenceFinite Q_E P = -Real.log pE := by
      unfold klDivergenceFinite
      have hpt : ∀ ω : Ω,
          (if Q_E ω = 0 then 0 else Q_E ω * Real.log (Q_E ω / P ω)) =
            Q_E ω * (-Real.log pE) := by
        intro ω
        dsimp [Q_E]
        by_cases hmem : ω ∈ E
        · have hne : P ω / pE ≠ 0 := ne_of_gt (div_pos (hP_pos ω) hpE)
          simp only [hmem, ↓reduceIte, hne]
          have hdiv : P ω / pE / P ω = 1 / pE := by
            field_simp [ne_of_gt (hP_pos ω), ne_of_gt hpE]
          rw [hdiv, one_div, Real.log_inv]
        · simp [hmem]
      calc
        ∑ ω : Ω, (if Q_E ω = 0 then 0 else Q_E ω * Real.log (Q_E ω / P ω))
            = ∑ ω : Ω, Q_E ω * (-Real.log pE) := Finset.sum_congr rfl (fun ω _ => hpt ω)
        _ = (∑ ω : Ω, Q_E ω) * (-Real.log pE) := by rw [← Finset.sum_mul]
        _ = -Real.log pE := by rw [hQE_sum, one_mul]
    exact ⟨hQE_nn, hQE_sum, hQE_kl⟩

private lemma dyadic_holder_dissemination_aux {Ω : Type*} [Fintype Ω]
    {P : Ω → ℝ} (hP_nn : ∀ ω, 0 ≤ P ω) :
    ∀ (k : ℕ) (F : Fin (2 ^ k) → Ω → ℝ) (B : ℝ),
      0 ≤ B →
      (∀ a ω, 0 ≤ F a ω) →
      (∀ a : Fin (2 ^ k), ∑ ω : Ω, P ω * (F a ω) ^ (2 ^ k) ≤ B) →
      ∑ ω : Ω, P ω * (∏ a : Fin (2 ^ k), F a ω) ≤ B := by
  intro k
  induction k with
  | zero =>
      intro F B _ _ hB
      have h0 := hB ⟨0, by norm_num⟩
      have hpt : ∀ ω : Ω, P ω * (∏ a : Fin (2 ^ 0), F a ω) = P ω * (F ⟨0, by norm_num⟩ ω) ^ (2 ^ 0) := by
        intro ω
        simp
      simpa [hpt] using h0
  | succ k ih =>
      intro F B hB0 hF_nn hF_bound
      let FL : Fin (2 ^ k) → Ω → ℝ := fun a ω => F (finProdFinEquiv (a, 0)) ω
      let FR : Fin (2 ^ k) → Ω → ℝ := fun a ω => F (finProdFinEquiv (a, 1)) ω
      let L_prod : Ω → ℝ := fun ω => ∏ a : Fin (2 ^ k), FL a ω
      let R_prod : Ω → ℝ := fun ω => ∏ a : Fin (2 ^ k), FR a ω
      have hsplit : ∀ ω : Ω, (∏ a : Fin (2 ^ (k + 1)), F a ω) = L_prod ω * R_prod ω := by
        intro ω
        have heq : (∏ a : Fin (2 ^ k * 2), F a ω) =
            ∏ p : Fin (2 ^ k) × Fin 2, F (finProdFinEquiv p) ω := by
          exact (Equiv.prod_comp finProdFinEquiv (fun a => F a ω)).symm
        change (∏ a : Fin (2 ^ k * 2), F a ω) = L_prod ω * R_prod ω
        rw [heq, Fintype.prod_prod_type]
        simp only [Fin.prod_univ_two, Fin.isValue, Finset.prod_mul_distrib]
        rfl
      have hL_sq_bound : ∑ ω : Ω, P ω * (L_prod ω) ^ 2 ≤ B := by
        have h_rew : ∀ ω : Ω, (L_prod ω) ^ 2 = ∏ a : Fin (2 ^ k), (FL a ω) ^ 2 := by
          intro ω; dsimp [L_prod]; rw [Finset.prod_pow]
        simp_rw [h_rew]
        apply ih (fun a ω => (FL a ω) ^ 2) B hB0 (fun a ω => sq_nonneg _)
        intro a
        have hpow : ∀ ω : Ω, ((FL a ω) ^ 2) ^ (2 ^ k) = (FL a ω) ^ (2 ^ (k + 1)) := by
          intro ω; rw [← pow_mul, mul_comm, ← pow_succ]
        simp_rw [hpow]
        exact hF_bound (finProdFinEquiv (a, 0))
      have hR_sq_bound : ∑ ω : Ω, P ω * (R_prod ω) ^ 2 ≤ B := by
        have h_rew : ∀ ω : Ω, (R_prod ω) ^ 2 = ∏ a : Fin (2 ^ k), (FR a ω) ^ 2 := by
          intro ω; dsimp [R_prod]; rw [Finset.prod_pow]
        simp_rw [h_rew]
        apply ih (fun a ω => (FR a ω) ^ 2) B hB0 (fun a ω => sq_nonneg _)
        intro a
        have hpow : ∀ ω : Ω, ((FR a ω) ^ 2) ^ (2 ^ k) = (FR a ω) ^ (2 ^ (k + 1)) := by
          intro ω; rw [← pow_mul, mul_comm, ← pow_succ]
        simp_rw [hpow]
        exact hF_bound (finProdFinEquiv (a, 1))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
        (fun ω => Real.sqrt (P ω) * L_prod ω) (fun ω => Real.sqrt (P ω) * R_prod ω)
      have hcs_lhs : (∑ ω : Ω, (Real.sqrt (P ω) * L_prod ω) * (Real.sqrt (P ω) * R_prod ω)) =
          ∑ ω : Ω, P ω * (∏ a : Fin (2 ^ (k + 1)), F a ω) := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [hsplit ω]
        have hsq : Real.sqrt (P ω) * Real.sqrt (P ω) = P ω := Real.mul_self_sqrt (hP_nn ω)
        calc
          (Real.sqrt (P ω) * L_prod ω) * (Real.sqrt (P ω) * R_prod ω)
              = (Real.sqrt (P ω) * Real.sqrt (P ω)) * (L_prod ω * R_prod ω) := by ring
          _ = P ω * (L_prod ω * R_prod ω) := by rw [hsq]
      have hcs_L : (∑ ω : Ω, (Real.sqrt (P ω) * L_prod ω) ^ 2) = ∑ ω : Ω, P ω * (L_prod ω) ^ 2 := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [mul_pow, Real.sq_sqrt (hP_nn ω)]
      have hcs_R : (∑ ω : Ω, (Real.sqrt (P ω) * R_prod ω) ^ 2) = ∑ ω : Ω, P ω * (R_prod ω) ^ 2 := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [mul_pow, Real.sq_sqrt (hP_nn ω)]
      rw [hcs_lhs, hcs_L, hcs_R] at hcs
      have hsum_nn : 0 ≤ ∑ ω : Ω, P ω * (∏ a : Fin (2 ^ (k + 1)), F a ω) :=
        Finset.sum_nonneg (fun ω _ => mul_nonneg (hP_nn ω) (Finset.prod_nonneg (fun a _ => hF_nn a ω)))
      have hL_nn : 0 ≤ ∑ ω : Ω, P ω * (L_prod ω) ^ 2 :=
        Finset.sum_nonneg (fun ω _ => mul_nonneg (hP_nn ω) (sq_nonneg _))
      have hsq_le : (∑ ω : Ω, P ω * (∏ a : Fin (2 ^ (k + 1)), F a ω)) ^ 2 ≤ B ^ 2 := by
        calc
          (∑ ω : Ω, P ω * (∏ a : Fin (2 ^ (k + 1)), F a ω)) ^ 2
              ≤ (∑ ω : Ω, P ω * (L_prod ω) ^ 2) * (∑ ω : Ω, P ω * (R_prod ω) ^ 2) := hcs
          _ ≤ B * B := mul_le_mul hL_sq_bound hR_sq_bound
              (Finset.sum_nonneg (fun ω _ => mul_nonneg (hP_nn ω) (sq_nonneg _))) hB0
          _ = B ^ 2 := (sq B).symm
      nlinarith

/-- **Theorem 2 (Necessary-and-Sufficient Peierls ↔ Relative-Entropy Equivalence, Subset-Binomial
Subgrid Expansion, and Dyadic `2^k`-Subgrid Generalized Hölder Dissemination)**:
Without assuming coarse reflection positivity:
1. Linear relative-entropy coercivity `∀ Q, t β 𝔼_Q[D] ≤ H(Q ‖ P) + ε₀` holds if and only if the
   exponential moment / all-event Peierls bound `P(E) ≤ exp(-t β m + ε₀)` holds across competing
   events and history laws;
2. On any sparse subgrid `G ⊆ S`, `∏_{x ∈ G} (1 + u 1_{x ∈ D}) = ∑_{Y ⊆ G} u^{|Y|} ∏_{x ∈ Y} 1_{x ∈ D}`,
   so subgrid Peierls decay `P(Y ⊆ D) ≤ r^{|Y|}` implies
   `𝔼_P[exp(λ |D ∩ G|)] ≤ (1 + (e^λ - 1) r)^{|G|} ≤ exp((e^λ - 1) r |G|)`;
3. Across `2^k` subgrids, uniform `2^k`-moment bounds `𝔼_P[F_a^{2^k}] ≤ B` disseminate via iterated
   Cauchy–Schwarz to `𝔼_P[∏_{a < 2^k} F_a] ≤ B`. -/
public theorem subgrid_dyadic_holder_dissemination_and_peierls_kl_iff
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (hP_pos : ∀ ω, 0 < P ω) (hP_sum : ∑ ω : Ω, P ω = 1) :
    (∀ (D : Ω → ℝ) (t β ε₀ : ℝ), 0 < t → 0 < β →
      ((∀ Q : Ω → ℝ, (∀ ω, 0 ≤ Q ω) → (∑ ω : Ω, Q ω = 1) →
          t * β * (∑ ω : Ω, Q ω * D ω) ≤ klDivergenceFinite Q P + ε₀) →
        ∀ (E : Finset Ω) (m : ℝ), (∀ ω ∈ E, m ≤ D ω) →
          ∑ ω ∈ E, P ω ≤ Real.exp (-t * β * m + ε₀)) ∧
      (∑ ω : Ω, P ω * Real.exp (t * β * D ω) ≤ Real.exp ε₀ →
        ∀ Q : Ω → ℝ, (∀ ω, 0 ≤ Q ω) → (∑ ω : Ω, Q ω = 1) →
          t * β * (∑ ω : Ω, Q ω * D ω) ≤ klDivergenceFinite Q P + ε₀)) ∧
    (∀ {S : Type*} [DecidableEq S] (G : Finset S) (ind : Ω → S → Bool),
      (∀ (u : ℝ) (ω : Ω),
        ∏ x ∈ G, (1 + u * (if ind ω x then (1 : ℝ) else 0)) =
          ∑ Y ∈ G.powerset, u ^ Y.card * (∏ x ∈ Y, if ind ω x then (1 : ℝ) else 0)) ∧
      (∀ (r lam : ℝ), 0 ≤ r → 0 ≤ lam →
        (∀ Y ∈ G.powerset,
          ∑ ω : Ω, P ω * (∏ x ∈ Y, if ind ω x then (1 : ℝ) else 0) ≤ r ^ Y.card) →
        ∑ ω : Ω, P ω * Real.exp (lam * (∑ x ∈ G, if ind ω x then (1 : ℝ) else 0)) ≤
          (1 + (Real.exp lam - 1) * r) ^ G.card ∧
        (1 + (Real.exp lam - 1) * r) ^ G.card ≤
          Real.exp ((Real.exp lam - 1) * r * (G.card : ℝ)))) ∧
    (∀ (k : ℕ) (F : Fin (2 ^ k) → Ω → ℝ) (B : ℝ),
      0 ≤ B → (∀ a ω, 0 ≤ F a ω) →
      (∀ a : Fin (2 ^ k), ∑ ω : Ω, P ω * (F a ω) ^ (2 ^ k) ≤ B) →
      ∑ ω : Ω, P ω * (∏ a : Fin (2 ^ k), F a ω) ≤ B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D t β ε₀ ht hβ
    refine ⟨?_, ?_⟩
    · intro h_kl E m hm
      by_cases hE_empty : E = ∅
      · subst hE_empty; simp [le_of_lt (Real.exp_pos _)]
      · have hpE_pos : 0 < ∑ ω ∈ E, P ω :=
          Finset.sum_pos (fun ω _ => hP_pos ω) (Finset.nonempty_of_ne_empty hE_empty)
        let pE := ∑ ω ∈ E, P ω
        let Q_E := fun ω : Ω => if ω ∈ E then P ω / pE else 0
        have hdvd := (donsker_varadhan_gibbs_variational_identity_and_conditioned_kl
          P P D hP_pos hP_sum (fun ω => le_of_lt (hP_pos ω)) hP_sum).2.2 E hpE_pos
        rcases hdvd with ⟨hQE_nn, hQE_sum, hQE_kl⟩
        have h_app := h_kl Q_E hQE_nn hQE_sum
        have h_mean : m ≤ ∑ ω : Ω, Q_E ω * D ω := by
          have h_eq : ∑ ω : Ω, Q_E ω * D ω = (∑ ω ∈ E, P ω * D ω) / pE := by
            dsimp [Q_E]
            calc
              ∑ ω : Ω, (if ω ∈ E then P ω / pE else 0) * D ω
                  = ∑ ω : Ω, (if ω ∈ E then P ω * D ω / pE else 0) := by
                    apply Finset.sum_congr rfl
                    intro ω _; split_ifs <;> ring
              _ = ∑ ω ∈ E, (P ω * D ω / pE) := by
                    rw [← Finset.sum_filter]
                    have hf : Finset.filter (fun ω => ω ∈ E) Finset.univ = E := by ext ω; simp
                    rw [hf]
              _ = (∑ ω ∈ E, P ω * D ω) / pE := by rw [← Finset.sum_div]
          rw [h_eq, le_div_iff₀ hpE_pos]
          calc
            m * pE = ∑ ω ∈ E, P ω * m := by
              dsimp [pE]; rw [← Finset.sum_mul, mul_comm]
            _ ≤ ∑ ω ∈ E, P ω * D ω :=
              Finset.sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hm ω hω) (le_of_lt (hP_pos ω)))
        have htb_pos : 0 < t * β := mul_pos ht hβ
        have h_log : Real.log pE ≤ -t * β * m + ε₀ := by
          have hmul := mul_le_mul_of_nonneg_left h_mean (le_of_lt htb_pos)
          rw [hQE_kl] at h_app
          linarith
        rw [← Real.exp_log hpE_pos]
        exact Real.exp_le_exp.mpr h_log
    · intro h_mgf Q hQ_nn hQ_sum
      have hdv := (donsker_varadhan_gibbs_variational_identity_and_conditioned_kl
        P Q (fun ω => t * β * D ω) hP_pos hP_sum hQ_nn hQ_sum).2.1 1
      rcases hdv with ⟨hZ_pos, h_ineq, _, _, _⟩
      have hZ_eq : (∑ ω : Ω, P ω * Real.exp (1 * (t * β * D ω))) =
          ∑ ω : Ω, P ω * Real.exp (t * β * D ω) := by
        simp_rw [one_mul]
      have hZ_pos' : 0 < ∑ ω : Ω, P ω * Real.exp (t * β * D ω) := by rwa [← hZ_eq]
      have hlog_le : Real.log (∑ ω : Ω, P ω * Real.exp (1 * (t * β * D ω))) ≤ ε₀ := by
        rw [hZ_eq, ← Real.log_exp ε₀]
        exact Real.log_le_log hZ_pos' h_mgf
      have hsum_eq : (1 : ℝ) * (∑ ω : Ω, Q ω * (t * β * D ω)) = t * β * (∑ ω : Ω, Q ω * D ω) := by
        rw [one_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω _; ring
      linarith
  · intro S _ G ind
    have h_binom : ∀ (u : ℝ) (ω : Ω),
        ∏ x ∈ G, (1 + u * (if ind ω x then (1 : ℝ) else 0)) =
          ∑ Y ∈ G.powerset, u ^ Y.card * (∏ x ∈ Y, if ind ω x then (1 : ℝ) else 0) := by
      intro u ω
      simp_rw [add_comm (1 : ℝ)]
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro Y _
      have h1 : (∏ _x ∈ G \ Y, (1 : ℝ)) = 1 := Finset.prod_const_one
      rw [h1, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
    refine ⟨h_binom, ?_⟩
    intro r lam hr hlam h_peierls
    let u := Real.exp lam - 1
    have hu_nn : 0 ≤ u := by
      dsimp [u]
      linarith [Real.one_le_exp hlam]
    have h_exp_prod : ∀ ω : Ω,
        Real.exp (lam * (∑ x ∈ G, if ind ω x then (1 : ℝ) else 0)) =
          ∏ x ∈ G, (1 + u * (if ind ω x then (1 : ℝ) else 0)) := by
      intro ω
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro x _
      dsimp [u]
      cases ind ω x
      · simp
      · simp
    have h_rhs_binom : (1 + u * r) ^ G.card =
        ∑ Y ∈ G.powerset, u ^ Y.card * r ^ Y.card := by
      calc
        (1 + u * r) ^ G.card = ∏ _x ∈ G, (u * r + 1) := by
          rw [Finset.prod_const, add_comm]
        _ = ∑ Y ∈ G.powerset, (∏ _x ∈ Y, (u * r)) * (∏ _x ∈ G \ Y, (1 : ℝ)) :=
          Finset.prod_add _ _ _
        _ = ∑ Y ∈ G.powerset, u ^ Y.card * r ^ Y.card := by
          apply Finset.sum_congr rfl
          intro Y _
          rw [Finset.prod_const, Finset.prod_const_one, mul_one, mul_pow]
    have h_mgf_le : ∑ ω : Ω, P ω * Real.exp (lam * (∑ x ∈ G, if ind ω x then (1 : ℝ) else 0)) ≤
        (1 + u * r) ^ G.card := by
      calc
        ∑ ω : Ω, P ω * Real.exp (lam * (∑ x ∈ G, if ind ω x then (1 : ℝ) else 0))
            = ∑ ω : Ω, P ω * (∑ Y ∈ G.powerset, u ^ Y.card *
                (∏ x ∈ Y, if ind ω x then (1 : ℝ) else 0)) := by
              apply Finset.sum_congr rfl
              intro ω _; rw [h_exp_prod ω, h_binom u ω]
        _ = ∑ Y ∈ G.powerset, u ^ Y.card *
              (∑ ω : Ω, P ω * (∏ x ∈ Y, if ind ω x then (1 : ℝ) else 0)) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro Y _
              apply Finset.sum_congr rfl
              intro ω _; ring
        _ ≤ ∑ Y ∈ G.powerset, u ^ Y.card * r ^ Y.card := by
              apply Finset.sum_le_sum
              intro Y hY
              exact mul_le_mul_of_nonneg_left (h_peierls Y hY) (pow_nonneg hu_nn Y.card)
        _ = (1 + u * r) ^ G.card := h_rhs_binom.symm
    have h_exp_ub : (1 + u * r) ^ G.card ≤ Real.exp (u * r * (G.card : ℝ)) := by
      have h1 : 1 + u * r ≤ Real.exp (u * r) := by linarith [Real.add_one_le_exp (u * r)]
      have hpow : (1 + u * r) ^ G.card ≤ (Real.exp (u * r)) ^ G.card :=
        pow_le_pow_left₀ (by positivity) h1 G.card
      have hexp_mul : (Real.exp (u * r)) ^ G.card = Real.exp (u * r * (G.card : ℝ)) := by
        rw [← Real.exp_nat_mul]; ring_nf
      linarith
    exact ⟨h_mgf_le, h_exp_ub⟩
  · exact dyadic_holder_dissemination_aux (fun ω => le_of_lt (hP_pos ω))

/-- **Theorem 3 (Single-Line Ancestral Puncture Proliferation vs. 91-Chord Dynamical Cone
Contraction, and Radius-1 Kinetic Stencil Projection Ceiling `< 0.94256 < 1`)**:
Certifies in zero-float rational arithmetic:
1. Under 1-loop `SU(2)` asymptotic freedom, the single-line ancestral union-bound rate satisfies
   `178123 / 1000000 < log 2 - 22 log 2 / (3 π²)`, forcing `2^n exp(-(22 log 2 / (3 π²)) n) → +∞`
   as `n → ∞`, whereas the 3-axis 91-chord dynamical cone contraction factor obeys
   `2 * (6400 / 12879)^3 < 2455 / 10000 < 1 / 4 < 1`;
2. The 1-step radius-1 kinetic stencil projection ceiling obeys
   `((1 / 3 + 2 √3 / π)^3) / π < 94256 / 100000 < 1`. -/
public theorem ancestral_puncture_proliferation_vs_cone_contraction_and_radius1_stencil_ceiling :
    (178123 / 1000000 : ℝ) < Real.log 2 - 22 * Real.log 2 / (3 * Real.pi ^ 2) ∧
    Filter.Tendsto (fun n : ℕ =>
      (2 : ℝ) ^ n * Real.exp (-(22 * Real.log 2 / (3 * Real.pi ^ 2)) * (n : ℝ)))
      Filter.atTop Filter.atTop ∧
    2 * ((6400 : ℝ) / 12879) ^ 3 < 2455 / 10000 ∧
    ((1 / 3 + 2 * Real.sqrt 3 / Real.pi) ^ 3) / Real.pi < 94256 / 100000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num at h ⊢
    exact h
  have hpi_pos : (0 : ℝ) < Real.pi := lt_trans (by norm_num) hpi_lo
  have hln2_lo : (693147 / 1000000 : ℝ) < Real.log 2 := log_two_rational_bounds.1
  have hln2_pos : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) hln2_lo
  have h_rate : (178123 / 1000000 : ℝ) < Real.log 2 - 22 * Real.log 2 / (3 * Real.pi ^ 2) := by
    have hpi_sq : (3141592 / 1000000 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
    have hdiv : 22 / (3 * Real.pi ^ 2) < 22 / (3 * (3141592 / 1000000 : ℝ) ^ 2) := by
      apply div_lt_div_of_pos_left (by norm_num) (by norm_num)
      linarith
    have hfac_pos : 0 < 1 - 22 / (3 * (3141592 / 1000000 : ℝ) ^ 2) := by norm_num
    have hrew : Real.log 2 - 22 * Real.log 2 / (3 * Real.pi ^ 2) =
        Real.log 2 * (1 - 22 / (3 * Real.pi ^ 2)) := by ring
    rw [hrew]
    calc
      (178123 / 1000000 : ℝ)
          < (693147 / 1000000 : ℝ) * (1 - 22 / (3 * (3141592 / 1000000 : ℝ) ^ 2)) := by norm_num
      _ < Real.log 2 * (1 - 22 / (3 * (3141592 / 1000000 : ℝ) ^ 2)) :=
          mul_lt_mul_of_pos_right hln2_lo hfac_pos
      _ < Real.log 2 * (1 - 22 / (3 * Real.pi ^ 2)) :=
          mul_lt_mul_of_pos_left (by linarith) hln2_pos
  have h_diverge : Filter.Tendsto (fun n : ℕ =>
      (2 : ℝ) ^ n * Real.exp (-(22 * Real.log 2 / (3 * Real.pi ^ 2)) * (n : ℝ)))
      Filter.atTop Filter.atTop := by
    let r := Real.log 2 - 22 * Real.log 2 / (3 * Real.pi ^ 2)
    have hr_pos : 0 < r := lt_trans (by norm_num) h_rate
    have h_eq : ∀ n : ℕ,
        (2 : ℝ) ^ n * Real.exp (-(22 * Real.log 2 / (3 * Real.pi ^ 2)) * (n : ℝ)) =
          Real.exp (r * (n : ℝ)) := by
      intro n
      have h2 : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [h2, ← Real.exp_add]
      dsimp [r]
      congr 1
      ring
    simp_rw [h_eq]
    exact Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop hr_pos tendsto_natCast_atTop_atTop)
  have h_cone : 2 * ((6400 : ℝ) / 12879) ^ 3 < 2455 / 10000 := by norm_num
  have h_stencil : ((1 / 3 + 2 * Real.sqrt 3 / Real.pi) ^ 3) / Real.pi < 94256 / 100000 := by
    have hs3 : Real.sqrt 3 < (1732051 / 1000000 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732051 / 1000000)]
      apply Real.sqrt_lt_sqrt (by norm_num)
      norm_num
    have hdiv_s3 : 2 * Real.sqrt 3 / Real.pi < 2 * (1732051 / 1000000 : ℝ) / (3141592 / 1000000 : ℝ) := by
      calc
        2 * Real.sqrt 3 / Real.pi < 2 * (1732051 / 1000000 : ℝ) / Real.pi :=
          div_lt_div_of_pos_right (by linarith) hpi_pos
        _ < 2 * (1732051 / 1000000 : ℝ) / (3141592 / 1000000 : ℝ) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
    have hbase_nn : 0 ≤ 1 / 3 + 2 * Real.sqrt 3 / Real.pi := by positivity
    have hcube : (1 / 3 + 2 * Real.sqrt 3 / Real.pi) ^ 3 <
        (1 / 3 + 2 * (1732051 / 1000000 : ℝ) / (3141592 / 1000000 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) hbase_nn (by decide)
    calc
      ((1 / 3 + 2 * Real.sqrt 3 / Real.pi) ^ 3) / Real.pi
          < ((1 / 3 + 2 * (1732051 / 1000000 : ℝ) / (3141592 / 1000000 : ℝ)) ^ 3) / Real.pi :=
            div_lt_div_of_pos_right hcube hpi_pos
      _ < ((1 / 3 + 2 * (1732051 / 1000000 : ℝ) / (3141592 / 1000000 : ℝ)) ^ 3) /
            (3141592 / 1000000 : ℝ) :=
            div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
      _ < 94256 / 100000 := by norm_num
  exact ⟨h_rate, h_diverge, h_cone, h_stencil⟩

/-! ## Section 2: Refutation of Fixed-Radius `UniformPhysicalBoxEntry` & Proportional-Torus / Isotropic-Cube Bridges to `ThermalTransfer.physical_gap_of_purity` -/

/-- **Theorem 4 (Refutation of Fixed-Radius `UniformPhysicalBoxEntry` on Diverging Spatial Volumes:
`ThermalTransfer` Bessel-Frame Lower Bound & `M = 2` Massive Multi-Cell Counterexample)**:
Directly on `ThermalTransfer H`:
1. Monotonicity `T.excess (2 * p) i₀ ≤ T.excess p i₀ ≤ T.defect p` for every top mode `i₀` and `p > 0`;
2. Whenever `M` spatially translated zero-mean observables have mode weights `w : Fin M → T.Index → ℝ`
   on a finite non-vacuum mode set `F` (`i₀ ∉ F`) satisfying the Bessel frame upper bound
   `∑_{a < M} w(a, j) ≤ Γ₀` (`Γ₀ > 0`) and uniform survival `c₀ ≤ ∑_{j ∈ F} (λ_j / λ_{i₀})^{2p} w(a, j)`,
   the purity defect obeys `M c₀ / Γ₀ ≤ T.defect p` (violating `T.defect p ≤ exp(-2 m R)` once
   `M > (Γ₀ / c₀) exp(-2 m R)`);
3. Explicitly, `M^3` decoupled massive 2-state spatial cells (`m = R = 1`) already violate
   `defect ≤ exp(-2)` at `M = 2` (`M^3 = 8`), and diverge to `+∞` as `M → ∞` for every `m, R > 0`. -/
public theorem fixed_radius_box_entry_bessel_frame_and_multicell_obstruction :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : ThermalTransfer H) (i₀ : T.Index) (p : ℕ),
      0 < T.value i₀ → (∀ j, T.value j ≤ T.value i₀) → 0 < p →
      T.excess (2 * p) i₀ ≤ T.excess p i₀ ∧ T.excess p i₀ ≤ T.defect p) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : ThermalTransfer H) (i₀ : T.Index) (p M : ℕ)
      (F : Finset T.Index) (w : Fin M → T.Index → ℝ) (Γ₀ c₀ : ℝ),
      0 < T.value i₀ → (∀ j, T.value j ≤ T.value i₀) → 0 < p →
      i₀ ∉ F → 0 < Γ₀ → (∀ a j, 0 ≤ w a j) →
      (∀ j ∈ F, ∑ a : Fin M, w a j ≤ Γ₀) →
      (∀ a : Fin M, c₀ ≤ ∑ j ∈ F, (T.value j / T.value i₀) ^ (2 * p) * w a j) →
      (M : ℝ) * c₀ / Γ₀ ≤ T.defect p) ∧
    (Real.exp (-2) < ((1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2))) ^ (2 ^ 3) - 1 ∧
      ∀ (m R : ℝ), 0 < m → 0 < R →
        Filter.Tendsto
          (fun M : ℕ => ((1 + Real.exp (-m * R)) ^ 2 / (1 + Real.exp (-2 * m * R))) ^ (M ^ 3) - 1)
          Filter.atTop Filter.atTop) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ _ T i₀ p hi₀ htop hp
    have h1 : T.excess (p + p) i₀ ≤ (1 : ℝ) ^ p * T.excess p i₀ :=
      T.excess_decay hi₀ (fun j _ => by simpa [one_mul] using htop j) hp p
    have h2p : 2 * p = p + p := two_mul p
    rw [← h2p, one_pow, one_mul] at h1
    exact ⟨h1, T.excess_le_defect hi₀ htop hp⟩
  · intro H _ _ _ T i₀ p M F w Γ₀ c₀ hi₀ htop hp hi₀F hΓ₀ hw_nn hw_frame hw_surv
    classical
    have h2p_pos : 0 < 2 * p := by omega
    have hpow : HasSum (fun j => (T.value j / T.value i₀) ^ (2 * p))
        (T.Z (2 * p) / T.value i₀ ^ (2 * p)) := by
      refine ((T.powers (2 * p) h2p_pos).div_const (T.value i₀ ^ (2 * p))).congr_fun ?_
      intro j
      rw [div_pow]
    have hfin_le := sum_le_hasSum (insert i₀ F)
      (fun j _ => pow_nonneg (div_nonneg (T.nonneg j) hi₀.le) (2 * p)) hpow
    rw [Finset.sum_insert hi₀F, div_self (ne_of_gt hi₀), one_pow] at hfin_le
    have hF_le_exc : ∑ j ∈ F, (T.value j / T.value i₀) ^ (2 * p) ≤ T.excess (2 * p) i₀ := by
      unfold ThermalTransfer.excess
      linarith
    have h1 : T.excess (p + p) i₀ ≤ (1 : ℝ) ^ p * T.excess p i₀ :=
      T.excess_decay hi₀ (fun j _ => by simpa [one_mul] using htop j) hp p
    rw [← two_mul p, one_pow, one_mul] at h1
    have h2 : T.excess p i₀ ≤ T.defect p := T.excess_le_defect hi₀ htop hp
    have h_sum_surv : (M : ℝ) * c₀ ≤ (∑ j ∈ F, (T.value j / T.value i₀) ^ (2 * p)) * Γ₀ := by
      calc
        (M : ℝ) * c₀ = ∑ _a : Fin M, c₀ := by simp
        _ ≤ ∑ a : Fin M, ∑ j ∈ F, (T.value j / T.value i₀) ^ (2 * p) * w a j :=
            Finset.sum_le_sum (fun a _ => hw_surv a)
        _ = ∑ j ∈ F, (T.value j / T.value i₀) ^ (2 * p) * (∑ a : Fin M, w a j) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.mul_sum]
        _ ≤ ∑ j ∈ F, (T.value j / T.value i₀) ^ (2 * p) * Γ₀ := by
            apply Finset.sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_left (hw_frame j hj)
              (pow_nonneg (div_nonneg (T.nonneg j) hi₀.le) (2 * p))
        _ = (∑ j ∈ F, (T.value j / T.value i₀) ^ (2 * p)) * Γ₀ := by
            rw [← Finset.sum_mul]
    rw [div_le_iff₀ hΓ₀]
    calc
      (M : ℝ) * c₀ ≤ (∑ j ∈ F, (T.value j / T.value i₀) ^ (2 * p)) * Γ₀ := h_sum_surv
      _ ≤ T.excess (2 * p) i₀ * Γ₀ := mul_le_mul_of_nonneg_right hF_le_exc hΓ₀.le
      _ ≤ T.excess p i₀ * Γ₀ := mul_le_mul_of_nonneg_right h1 hΓ₀.le
      _ ≤ T.defect p * Γ₀ := mul_le_mul_of_nonneg_right h2 hΓ₀.le
  · refine ⟨?_, ?_⟩
    · have hs := exp_degree6_sandwich (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      let p_lo := expPoly6 (1 / 2 : ℝ)
      let p_hi := expPoly6 (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 7 / 4320
      have hp_lo_pos : 0 < p_lo := by dsimp [p_lo]; unfold expPoly6; norm_num
      have he_lo : p_lo ^ 2 ≤ Real.exp 1 := by
        have hsq : p_lo ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hp_lo_pos.le hs.1 2
        have hrew : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        linarith
      have he_hi : Real.exp 1 ≤ p_hi ^ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ p_hi ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hs.2 2
        have hrew : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        linarith
      have hp_hi_sq_pos : 0 < p_hi ^ 2 := lt_of_lt_of_le (Real.exp_pos 1) he_hi
      have hp_lo_sq_pos : 0 < p_lo ^ 2 := sq_pos_of_pos hp_lo_pos
      have hem1_lb : 1 / p_hi ^ 2 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) he_hi
      have hem2_ub : Real.exp (-2) ≤ 1 / p_lo ^ 4 := by
        have he2 : p_lo ^ 4 ≤ Real.exp 2 := by
          have hsq : (p_lo ^ 2) ^ 2 ≤ (Real.exp 1) ^ 2 :=
            pow_le_pow_left₀ hp_lo_sq_pos.le he_lo 2
          have hrew1 : (p_lo ^ 2) ^ 2 = p_lo ^ 4 := by ring
          have hrew2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
          linarith
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity : 0 < p_lo ^ 4) he2
      have hnum : (1 + 1 / p_lo ^ 4) ^ 9 < (1 + 1 / p_hi ^ 2) ^ 16 := by
        dsimp [p_lo, p_hi]; unfold expPoly6; norm_num
      have h16 : (1 + 1 / p_hi ^ 2) ^ 16 ≤ (1 + Real.exp (-1)) ^ 16 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 16
      have h9 : (1 + Real.exp (-2)) ^ 9 ≤ (1 + 1 / p_lo ^ 4) ^ 9 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 9
      have h_ineq : (1 + Real.exp (-2)) ^ 9 < (1 + Real.exp (-1)) ^ 16 :=
        lt_of_le_of_lt h9 (lt_of_lt_of_le hnum h16)
      have hden_pos : 0 < (1 + Real.exp (-2)) ^ 8 := by positivity
      have hrew_pow : (((1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2))) ^ (2 ^ 3)) =
          (1 + Real.exp (-1)) ^ 16 / (1 + Real.exp (-2)) ^ 8 := by
        rw [div_pow]; ring_nf
      rw [hrew_pow, lt_sub_iff_add_lt, lt_div_iff₀ hden_pos]
      have h9_eq : (Real.exp (-2) + 1) * (1 + Real.exp (-2)) ^ 8 = (1 + Real.exp (-2)) ^ 9 := by
        ring
      linarith
    · intro m R hm hR
      let r := Real.exp (-m * R)
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hr2_eq : Real.exp (-2 * m * R) = r ^ 2 := by
        dsimp [r]; rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hr2_eq]
      let q := (1 + r) ^ 2 / (1 + r ^ 2)
      have hq_gt1 : 1 < q := by
        dsimp [q]
        rw [one_lt_div (by positivity : 0 < 1 + r ^ 2)]
        nlinarith
      have h_cube : Filter.Tendsto (fun M : ℕ => M ^ 3) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b, fun M hM => ?_⟩
        by_cases hM0 : M = 0
        · subst hM0; omega
        · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
          have hsq : 1 ≤ M * M := Nat.mul_le_mul hM1 hM1
          calc
            b ≤ M := hM
            _ = M * 1 := (Nat.mul_one M).symm
            _ ≤ M * (M * M) := Nat.mul_le_mul_left M hsq
            _ = M ^ 3 := by ring
      have h_pow : Filter.Tendsto (fun M : ℕ => q ^ (M ^ 3)) Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hq_gt1).comp h_cube
      exact Filter.Tendsto.atTop_add h_pow tendsto_const_nhds

/-- **Theorem 5 (Direct Proportional-Torus Two-Box Bridge to `ThermalTransfer.physical_gap_of_purity`)**:
Along proportional growing tori `p_k = 2^{n_k} p_{0,k}` with bounded physical seed scale
`r_min ≤ a_k p_{0,k} ≤ r_max` (`0 < r_min ≤ r_max`) and diverging dyadic depth `n_k → +∞`, any
dyadic two-box contraction envelope `(T k).defect p_k ≤ C₀ exp(-c · 2^{n_k})` (`C₀, c > 0`, as
certified by `wilsonTwoBox_contraction_uniform`) implies `(T k).defect p_k ≤ exp(-Δ (a_k p_k))`
with `Δ = c / (2 r_max) > 0` and discharges `ThermalTransfer.physical_gap_of_purity` directly with
zero fixed-radius cross-aspect spatial transfer. -/
public theorem proportional_growing_torus_two_box_bridge_to_physical_gap_of_purity
    {J : Type*} {G : ℕ → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, InnerProductSpace ℂ (G k)] [∀ k, CompleteSpace (G k)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ≥0 → H →L[ℂ] H) (hU₀ : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hpos : ∀ t, (U t).IsPositive)
    (Ω : H) (hunit : ‖Ω‖ = 1) (hinv : ∀ t, U t Ω = Ω)
    (q : J → H) (hq : DenseRange q)
    (T : ∀ k, ThermalTransfer (G k)) (p₀ n : ℕ → ℕ)
    (w : ℕ → J → ℕ) (A : ∀ k, J → (G k →L[ℂ] G k))
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ha₀ : Filter.Tendsto a Filter.atTop (𝓝 0))
    {r_min r_max C₀ c : ℝ} (hr_min : 0 < r_min) (hr_le : r_min ≤ r_max)
    (hC₀ : 0 < C₀) (hc : 0 < c)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hseed : ∀ᶠ k in Filter.atTop,
      r_min ≤ a k * (p₀ k : ℝ) ∧ a k * (p₀ k : ℝ) ≤ r_max)
    (hcontract : ∀ᶠ k in Filter.atTop,
      (T k).defect (2 ^ (n k) * p₀ k) ≤ C₀ * Real.exp (-c * (2 : ℝ) ^ (n k)))
    (hw : ∀ j, ∃ B : ℝ, ∀ᶠ k in Filter.atTop, a k * (w k j : ℝ) ≤ B)
    (hD : ∀ j, Filter.Tendsto
      (fun k => (T k).defect (2 ^ (n k) * p₀ k) *
        (T k).fourth (2 ^ (n k) * p₀ k) (w k j) (A k j))
      Filter.atTop (𝓝 0))
    (hconv : ∀ j (t : ℝ≥0), Filter.Tendsto
      (fun k => (T k).covariance (2 ^ (n k) * p₀ k) (w k j) ⌊(t : ℝ) / a k⌋₊ (A k j))
      Filter.atTop (𝓝 (connected U Ω (q j) t))) :
    let p : ℕ → ℕ := fun k => 2 ^ (n k) * p₀ k
    let Δ : ℝ := c / (2 * r_max)
    0 < Δ ∧
    Filter.Tendsto (fun k => a k * (p k : ℝ)) Filter.atTop Filter.atTop ∧
    (∀ᶠ k in Filter.atTop, (T k).defect (p k) ≤ Real.exp (-Δ * (a k * (p k : ℝ)))) ∧
    (∀ u : ℝ≥0, spectrum ℝ (vacuumRestriction (U u) Ω) ⊆ Set.Icc 0 (Real.exp (-Δ * (u : ℝ)))) := by
  dsimp only
  let p : ℕ → ℕ := fun k => 2 ^ (n k) * p₀ k
  let Δ : ℝ := c / (2 * r_max)
  have hr_max : 0 < r_max := lt_of_lt_of_le hr_min hr_le
  have hΔ : 0 < Δ := div_pos hc (by linarith)
  have h2pow : Filter.Tendsto (fun k => (2 : ℝ) ^ (n k)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hn
  have hP : Filter.Tendsto (fun k => a k * (p k : ℝ)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono' Filter.atTop (f₁ := fun k => r_min * (2 : ℝ) ^ (n k))
    · filter_upwards [hseed] with k hk
      dsimp [p]
      push_cast
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (n k) := by positivity
      calc
        r_min * (2 : ℝ) ^ (n k) ≤ (a k * (p₀ k : ℝ)) * (2 : ℝ) ^ (n k) :=
          mul_le_mul_of_nonneg_right hk.1 h2_nn
        _ = a k * ((2 : ℝ) ^ (n k) * (p₀ k : ℝ)) := by ring
    · exact Filter.Tendsto.const_mul_atTop hr_min h2pow
  have hd : ∀ᶠ k in Filter.atTop, (T k).defect (p k) ≤ Real.exp (-Δ * (a k * (p k : ℝ))) := by
    have h_large : ∀ᶠ k in Filter.atTop,
        max (0 : ℝ) (Real.log C₀) ≤ (c / 2) * (2 : ℝ) ^ (n k) :=
      (Filter.tendsto_atTop.mp (Filter.Tendsto.const_mul_atTop (half_pos hc) h2pow)) _
    filter_upwards [hseed, hcontract, h_large] with k hk hck hlk
    have hlog_le : Real.log C₀ ≤ (c / 2) * (2 : ℝ) ^ (n k) :=
      le_trans (le_max_right 0 (Real.log C₀)) hlk
    have hC_le : C₀ ≤ Real.exp ((c / 2) * (2 : ℝ) ^ (n k)) := by
      rw [← Real.exp_log hC₀]
      exact Real.exp_le_exp.mpr hlog_le
    have h_time_ub : Δ * (a k * (p k : ℝ)) ≤ (c / 2) * (2 : ℝ) ^ (n k) := by
      dsimp [Δ, p]
      push_cast
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (n k) := by positivity
      have hap : a k * ((2 : ℝ) ^ (n k) * (p₀ k : ℝ)) ≤ r_max * (2 : ℝ) ^ (n k) := by
        calc
          a k * ((2 : ℝ) ^ (n k) * (p₀ k : ℝ)) = (a k * (p₀ k : ℝ)) * (2 : ℝ) ^ (n k) := by ring
          _ ≤ r_max * (2 : ℝ) ^ (n k) := mul_le_mul_of_nonneg_right hk.2 h2_nn
      calc
        (c / (2 * r_max)) * (a k * ((2 : ℝ) ^ (n k) * (p₀ k : ℝ)))
            ≤ (c / (2 * r_max)) * (r_max * (2 : ℝ) ^ (n k)) :=
              mul_le_mul_of_nonneg_left hap hΔ.le
        _ = (c / 2) * (2 : ℝ) ^ (n k) := by
              field_simp [ne_of_gt hr_max]
    calc
      (T k).defect (p k) ≤ C₀ * Real.exp (-c * (2 : ℝ) ^ (n k)) := hck
      _ ≤ Real.exp ((c / 2) * (2 : ℝ) ^ (n k)) * Real.exp (-c * (2 : ℝ) ^ (n k)) :=
          mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * (2 : ℝ) ^ (n k)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-Δ * (a k * (p k : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
  refine ⟨hΔ, hP, hd, ?_⟩
  intro u
  exact ThermalTransfer.physical_gap_of_purity
    U hU₀ hadd hpos Ω hunit hinv q hq T p w A ha ha₀ hP hw hΔ hd hD hconv u

/-- **Theorem 6 (Sharp Undegraded Mass-Gap Recovery `Δ = m₀` Under Polynomial Spatial-Volume
Multiplicity `(a_k p_k)^d exp(-m₀ a_k p_k)`)**:
On isotropic 4-cubes or general polynomially growing spatial volumes where
`(T k).defect p_k ≤ C_vol (a_k p_k)^d exp(-m₀ (a_k p_k))` with `a_k p_k → +∞` (`m₀ > 0`),
every `m ∈ (0, m₀)` eventually satisfies `(T k).defect p_k ≤ exp(-m (a_k p_k))`, and intersection
across all `m ∈ (0, m₀)` via `ThermalTransfer.physical_gap_of_purity` recovers the full sharp
continuum spectral gap `spectrum ℝ (vacuumRestriction (U u) Ω) ⊆ [0, exp(-m₀ u)]`. -/
public theorem polynomial_volume_isotropic_cube_sharp_mass_gap_recovery
    {J : Type*} {G : ℕ → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, InnerProductSpace ℂ (G k)] [∀ k, CompleteSpace (G k)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ≥0 → H →L[ℂ] H) (hU₀ : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hpos : ∀ t, (U t).IsPositive)
    (Ω : H) (hunit : ‖Ω‖ = 1) (hinv : ∀ t, U t Ω = Ω)
    (q : J → H) (hq : DenseRange q)
    (T : ∀ k, ThermalTransfer (G k)) (p : ℕ → ℕ)
    (w : ℕ → J → ℕ) (A : ∀ k, J → (G k →L[ℂ] G k))
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ha₀ : Filter.Tendsto a Filter.atTop (𝓝 0))
    (hP : Filter.Tendsto (fun k => a k * (p k : ℝ)) Filter.atTop Filter.atTop)
    {C_vol m₀ : ℝ} (hC_vol : 0 < C_vol) (hm₀ : 0 < m₀) (d : ℕ)
    (hd_poly : ∀ᶠ k in Filter.atTop,
      (T k).defect (p k) ≤ C_vol * (a k * (p k : ℝ)) ^ d * Real.exp (-m₀ * (a k * (p k : ℝ))))
    (hw : ∀ j, ∃ B : ℝ, ∀ᶠ k in Filter.atTop, a k * (w k j : ℝ) ≤ B)
    (hD : ∀ j, Filter.Tendsto
      (fun k => (T k).defect (p k) * (T k).fourth (p k) (w k j) (A k j))
      Filter.atTop (𝓝 0))
    (hconv : ∀ j (t : ℝ≥0), Filter.Tendsto
      (fun k => (T k).covariance (p k) (w k j) ⌊(t : ℝ) / a k⌋₊ (A k j))
      Filter.atTop (𝓝 (connected U Ω (q j) t))) :
    (∀ m ∈ Set.Ioo 0 m₀, ∀ᶠ k in Filter.atTop,
      (T k).defect (p k) ≤ Real.exp (-m * (a k * (p k : ℝ)))) ∧
    (∀ u : ℝ≥0, spectrum ℝ (vacuumRestriction (U u) Ω) ⊆ Set.Icc 0 (Real.exp (-m₀ * (u : ℝ)))) := by
  have hd_sub : ∀ m ∈ Set.Ioo 0 m₀, ∀ᶠ k in Filter.atTop,
      (T k).defect (p k) ≤ Real.exp (-m * (a k * (p k : ℝ))) := by
    intro m hm
    let ε := m₀ - m
    have hε : 0 < ε := sub_pos.mpr hm.2
    let δ := ε / (2 * ((d : ℝ) + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    let K_const := C_vol / δ ^ d
    have hK_pos : 0 < K_const := div_pos hC_vol (pow_pos hδ d)
    have h_large : ∀ᶠ k in Filter.atTop,
        max (1 : ℝ) (2 * max 0 (Real.log K_const) / ε) ≤ a k * (p k : ℝ) :=
      (Filter.tendsto_atTop.mp hP) _
    filter_upwards [hd_poly, h_large] with k hdk hlk
    let x := a k * (p k : ℝ)
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlk)
    have h_pow_le : x ^ d ≤ Real.exp ((ε / 2) * x) / δ ^ d := by
      rw [le_div_iff₀ (pow_pos hδ d), ← mul_pow]
      have h1 : x * δ ≤ Real.exp (x * δ) := by linarith [Real.add_one_le_exp (x * δ)]
      have hpow : (x * δ) ^ d ≤ (Real.exp (x * δ)) ^ d :=
        pow_le_pow_left₀ (by positivity) h1 d
      have hexp_d : (Real.exp (x * δ)) ^ d = Real.exp ((d : ℝ) * (x * δ)) := by
        rw [← Real.exp_nat_mul]
      have hd_le : (d : ℝ) * (x * δ) ≤ (ε / 2) * x := by
        dsimp [δ]
        have hd1 : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
        have hpos_den : 0 < 2 * ((d : ℝ) + 1) := by positivity
        calc
          (d : ℝ) * (x * (ε / (2 * ((d : ℝ) + 1))))
              = (x * ε) * ((d : ℝ) / (2 * ((d : ℝ) + 1))) := by ring
          _ ≤ (x * ε) * (((d : ℝ) + 1) / (2 * ((d : ℝ) + 1))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact div_le_div_of_nonneg_right hd1 hpos_den.le
          _ = (ε / 2) * x := by
                field_simp [ne_of_gt (by positivity : 0 < (d : ℝ) + 1)]
      exact le_trans hpow (by rw [hexp_d]; exact Real.exp_le_exp.mpr hd_le)
    have hK_le : K_const ≤ Real.exp ((ε / 2) * x) := by
      rw [← Real.exp_log hK_pos]
      apply Real.exp_le_exp.mpr
      have h2 := le_trans (le_max_right 1 (2 * max 0 (Real.log K_const) / ε)) hlk
      have h3 : 2 * max 0 (Real.log K_const) ≤ ε * x := by
        have hmul := (div_le_iff₀ hε).mp h2
        linarith
      have h4 : Real.log K_const ≤ max 0 (Real.log K_const) := le_max_right 0 _
      linarith
    calc
      (T k).defect (p k) ≤ C_vol * x ^ d * Real.exp (-m₀ * x) := hdk
      _ ≤ C_vol * (Real.exp ((ε / 2) * x) / δ ^ d) * Real.exp (-m₀ * x) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left h_pow_le hC_vol.le
      _ = K_const * Real.exp ((ε / 2) * x) * Real.exp (-m₀ * x) := by
            dsimp [K_const]; ring
      _ ≤ Real.exp ((ε / 2) * x) * Real.exp ((ε / 2) * x) * Real.exp (-m₀ * x) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le
      _ = Real.exp (-m * x) := by
            rw [← Real.exp_add, ← Real.exp_add]
            dsimp [ε]; congr 1; ring
  refine ⟨hd_sub, ?_⟩
  intro u μ hμ
  have h_all : ∀ m ∈ Set.Ioo 0 m₀, 0 ≤ μ ∧ μ ≤ Real.exp (-m * (u : ℝ)) := fun m hm =>
    ThermalTransfer.physical_gap_of_purity
      U hU₀ hadd hpos Ω hunit hinv q hq T p w A ha ha₀ hP hw hm.1 (hd_sub m hm) hD hconv u hμ
  have h_half : (m₀ / 2) ∈ Set.Ioo 0 m₀ := ⟨by linarith, by linarith⟩
  refine ⟨(h_all (m₀ / 2) h_half).1, ?_⟩
  by_contra h_gt
  push Not at h_gt
  by_cases hu0 : (u : ℝ) = 0
  · have h1 := (h_all (m₀ / 2) h_half).2
    rw [hu0] at h1 h_gt
    simp at h1 h_gt
    linarith
  · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.property (Ne.symm hu0)
    have hμ_pos : 0 < μ := lt_trans (Real.exp_pos _) h_gt
    have hμ_lt1 : μ < 1 := by
      have h1 := (h_all (m₀ / 2) h_half).2
      have hexp_lt1 : Real.exp (-(m₀ / 2) * (u : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      exact lt_of_le_of_lt h1 hexp_lt1
    have hlog_neg : Real.log μ < 0 := Real.log_neg hμ_pos hμ_lt1
    have hlog_gt : -m₀ * (u : ℝ) < Real.log μ := by
      have h := Real.log_lt_log (Real.exp_pos _) h_gt
      rwa [Real.log_exp] at h
    let m_star := (-Real.log μ / (u : ℝ) + m₀) / 2
    have hm_star_pos : 0 < m_star := by
      dsimp [m_star]
      have hdiv_pos : 0 < -Real.log μ / (u : ℝ) := div_pos (by linarith) hu_pos
      linarith
    have hm_star_lt : m_star < m₀ := by
      dsimp [m_star]
      have hdiv_lt : -Real.log μ / (u : ℝ) < m₀ := by
        rw [div_lt_iff₀ hu_pos]; linarith
      linarith
    have h_contrad := (h_all m_star ⟨hm_star_pos, hm_star_lt⟩).2
    have h_exp_lt : Real.exp (-m_star * (u : ℝ)) < μ := by
      rw [← Real.exp_log hμ_pos]
      apply Real.exp_lt_exp.mpr
      dsimp [m_star]
      have hcancel : ((-Real.log μ / (u : ℝ) + m₀) / 2) * (u : ℝ) =
          (-Real.log μ + m₀ * (u : ℝ)) / 2 := by
        field_simp [ne_of_gt hu_pos]
      linarith
    linarith

/-! ## Section 3: Quasiconcave Secant + AM-GM Linear-`|Γ|` Electric–Magnetic Doubling Growth `> 3 q`, All-`q` Nonnegative Witten–Dyon Counterexamples, and `2×`-Sharpened KP–Cauchy Polymer Differentiation + Iso-Coupling Path Repair -/

/-- **Theorem 7 (Quasiconcave Endpoint Extremality & Closed-Form Secant + AM-GM Linear-`|Γ|`
Electric–Magnetic Doubling Growth `> 3 q` Across All Center Orders `q ≥ 2`)**:
1. The Parseval ratio `g(x) = (A + x)² / (B + x²)` (`A, B > 0`) attains its global maximum
   `A² / B + 1` at `x = B / A` and its minimum on any nonnegative interval `[x_L, x_U]` at an
   endpoint (`min (g x_L) (g x_U) ≤ g x`);
2. For all `A, B_tilde, γ, U` with `γ > 0` and `B_tilde + γ U > 0`,
   `4 (γ A - B_tilde) / γ² ≤ (A + U)² / (B_tilde + γ U)`;
3. Across **every** finite Abelian center order `q ≥ 2` (`|Γ| = q`) and any `l₀ ∈ [983/1000, 1]`
   (`θ = 483/500`), the Secant + AM-GM lower bound satisfies
   `3 q < 4 (γ A_min - B_tilde) / γ² ≤ (A_min + U)² / (B_tilde + γ U)` for all `U ≥ 0`, breaking
   the bounded `< 4` 4-star sum ceiling and growing linearly with `|Γ| → +∞`. -/
public theorem quasiconcave_secant_amgm_linear_center_order_doubling_growth :
    (∀ (A B : ℝ), 0 < A → 0 < B →
      let g := fun x : ℝ => (A + x) ^ 2 / (B + x ^ 2)
      g (B / A) = A ^ 2 / B + 1 ∧
      (∀ x : ℝ, g x ≤ A ^ 2 / B + 1) ∧
      (∀ x_L x x_U : ℝ, 0 ≤ x_L → x_L ≤ x → x ≤ x_U → min (g x_L) (g x_U) ≤ g x)) ∧
    (∀ (A B_tilde γ U : ℝ), 0 < γ → 0 < B_tilde + γ * U →
      4 * (γ * A - B_tilde) / γ ^ 2 ≤ (A + U) ^ 2 / (B_tilde + γ * U)) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (l₀ U : ℝ), 983 / 1000 ≤ l₀ → l₀ ≤ 1 → 0 ≤ U →
      let θ : ℝ := 483 / 500
      let l₁ : ℝ := (2 * (q : ℝ) * θ - 1) / (q : ℝ) ^ 3
      let l₂ : ℝ := θ / (q : ℝ) ^ 2
      let A_min : ℝ := Real.sqrt l₀ + 3 * ((q : ℝ) - 1) * Real.sqrt l₁ +
        3 * ((q : ℝ) - 1) ^ 2 * Real.sqrt l₂
      let B_tilde : ℝ := l₀ + 3 * ((q : ℝ) - 1) * l₁ + 3 * ((q : ℝ) - 1) ^ 2 * l₂ +
        (1 - Real.sqrt l₀) * (Real.sqrt l₀ - Real.sqrt l₁)
      let γ : ℝ := 1 + Real.sqrt l₁
      3 * (q : ℝ) < 4 * (γ * A_min - B_tilde) / γ ^ 2 ∧
      3 * (q : ℝ) < (A_min + U) ^ 2 / (B_tilde + γ * U)) := by
  have h_amgm : ∀ (A B_tilde γ U : ℝ), 0 < γ → 0 < B_tilde + γ * U →
      4 * (γ * A - B_tilde) / γ ^ 2 ≤ (A + U) ^ 2 / (B_tilde + γ * U) := by
    intro A B_tilde γ U hγ hden
    rw [div_le_div_iff₀ (sq_pos_of_pos hγ) hden]
    have h_ident : (A + U) ^ 2 * γ ^ 2 - 4 * (γ * A - B_tilde) * (B_tilde + γ * U) =
        (γ * U - (γ * A - 2 * B_tilde)) ^ 2 := by ring
    nlinarith [sq_nonneg (γ * U - (γ * A - 2 * B_tilde))]
  refine ⟨?_, h_amgm, ?_⟩
  · intro A B hA hB
    dsimp only
    let g := fun x : ℝ => (A + x) ^ 2 / (B + x ^ 2)
    have h_peak_eq : g (B / A) = A ^ 2 / B + 1 := by
      dsimp [g]
      field_simp [ne_of_gt hA, ne_of_gt hB]
    have h_peak_ub : ∀ x : ℝ, g x ≤ A ^ 2 / B + 1 := by
      intro x
      dsimp [g]
      have hden : 0 < B + x ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      have hrew : (A ^ 2 / B + 1) * (B + x ^ 2) - (A + x) ^ 2 =
          (A * x - B) ^ 2 / B := by
        field_simp [ne_of_gt hB]
        ring
      have hnn : 0 ≤ (A * x - B) ^ 2 / B := div_nonneg (sq_nonneg _) hB.le
      linarith
    have h_quasiconcave : ∀ x_L x x_U : ℝ, 0 ≤ x_L → x_L ≤ x → x ≤ x_U →
        min (g x_L) (g x_U) ≤ g x := by
      intro x_L x x_U hxL0 hxL hxU
      have h_diff : ∀ u v : ℝ,
          (A + u) ^ 2 * (B + v ^ 2) - (A + v) ^ 2 * (B + u ^ 2) =
            (u - v) * ((A + u) * (B - A * v) + (A + v) * (B - A * u)) := by
        intro u v; ring
      by_cases hcase : x ≤ B / A
      · apply le_trans (min_le_left _ _)
        dsimp [g]
        rw [div_le_div_iff₀ (by positivity : 0 < B + x_L ^ 2) (by positivity : 0 < B + x ^ 2)]
        have hAx : A * x ≤ B := (le_div_iff₀' hA).mp hcase
        have hAxL : A * x_L ≤ B := le_trans (mul_le_mul_of_nonneg_left hxL hA.le) hAx
        have h1 : 0 ≤ B - A * x := by linarith
        have h2 : 0 ≤ B - A * x_L := by linarith
        have h3 : 0 ≤ A + x := by linarith
        have h4 : 0 ≤ A + x_L := by linarith
        have h5 : 0 ≤ x - x_L := by linarith
        have hprod : 0 ≤ (x - x_L) * ((A + x) * (B - A * x_L) + (A + x_L) * (B - A * x)) :=
          mul_nonneg h5 (add_nonneg (mul_nonneg h3 h2) (mul_nonneg h4 h1))
        have hid := h_diff x x_L
        linarith
      · push Not at hcase
        apply le_trans (min_le_right _ _)
        dsimp [g]
        rw [div_le_div_iff₀ (by positivity : 0 < B + x_U ^ 2) (by positivity : 0 < B + x ^ 2)]
        have hAx : B < A * x := (div_lt_iff₀' hA).mp hcase
        have hAxU : B < A * x_U := lt_of_lt_of_le hAx (mul_le_mul_of_nonneg_left hxU hA.le)
        have h1 : B - A * x ≤ 0 := by linarith
        have h2 : B - A * x_U ≤ 0 := by linarith
        have h3 : 0 ≤ A + x := by linarith
        have h4 : 0 ≤ A + x_U := by linarith
        have h5 : x - x_U ≤ 0 := by linarith
        have hprod : 0 ≤ (x - x_U) * ((A + x) * (B - A * x_U) + (A + x_U) * (B - A * x)) :=
          mul_nonneg_of_nonpos_of_nonpos h5
            (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h3 h2)
              (mul_nonpos_of_nonneg_of_nonpos h4 h1))
        have hid := h_diff x x_U
        linarith
    exact ⟨h_peak_eq, h_peak_ub, h_quasiconcave⟩
  · intro q hq l₀ U hl₀_lo hl₀_hi hU
    dsimp only
    let θ : ℝ := 483 / 500
    let l₁ : ℝ := (2 * (q : ℝ) * θ - 1) / (q : ℝ) ^ 3
    let l₂ : ℝ := θ / (q : ℝ) ^ 2
    let A_min : ℝ := Real.sqrt l₀ + 3 * ((q : ℝ) - 1) * Real.sqrt l₁ +
      3 * ((q : ℝ) - 1) ^ 2 * Real.sqrt l₂
    let B_tilde : ℝ := l₀ + 3 * ((q : ℝ) - 1) * l₁ + 3 * ((q : ℝ) - 1) ^ 2 * l₂ +
      (1 - Real.sqrt l₀) * (Real.sqrt l₀ - Real.sqrt l₁)
    let γ : ℝ := 1 + Real.sqrt l₁
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hq_cu_lb : 4 * (q : ℝ) ≤ (q : ℝ) ^ 3 := by
      have hsq : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq hq_pos.le
      linarith [show (q : ℝ) * (q : ℝ) ^ 2 = (q : ℝ) ^ 3 by ring,
                show (q : ℝ) * 4 = 4 * (q : ℝ) by ring]
    have hl₁_le_l₀ : l₁ ≤ l₀ := by
      dsimp [l₁, θ]
      have hle : (2 * (q : ℝ) * (483 / 500) - 1) ≤ (983 / 1000) * (q : ℝ) ^ 3 := by linarith
      exact le_trans ((div_le_iff₀ (pow_pos hq_pos 3)).mpr hle) hl₀_lo
    have hl₁_pos : 0 < l₁ := by
      dsimp [l₁, θ]
      apply div_pos _ (pow_pos hq_pos 3)
      linarith
    have hγ_pos : 0 < γ := by dsimp [γ]; positivity
    have hsq0_le1 : Real.sqrt l₀ ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hl₀_hi
    have h_Bt_pos : 0 < B_tilde := by
      dsimp [B_tilde]
      have hsq_le : Real.sqrt l₁ ≤ Real.sqrt l₀ := Real.sqrt_le_sqrt hl₁_le_l₀
      have hterm : 0 ≤ (1 - Real.sqrt l₀) * (Real.sqrt l₀ - Real.sqrt l₁) :=
        mul_nonneg (by linarith) (by linarith)
      have hl₂_nn : 0 ≤ l₂ := by dsimp [l₂, θ]; positivity
      nlinarith
    have h_mono_gam : ∀ (A_lo B_hi γ_lo γ_hi : ℝ),
        0 < γ_lo → γ_lo ≤ γ → γ ≤ γ_hi →
        A_lo ≤ A_min → B_tilde ≤ B_hi → 2 * B_hi ≤ γ_lo * A_lo →
        4 * (γ_hi * A_lo - B_hi) / γ_hi ^ 2 ≤ 4 * (γ * A_min - B_tilde) / γ ^ 2 := by
      intro A_lo B_hi γ_lo γ_hi hγ_lo hγ1 hγ2 hA_le hB_le h2B
      have hγ_hi : 0 < γ_hi := lt_of_lt_of_le hγ_pos hγ2
      have h_step1 : 4 * (γ * A_lo - B_hi) / γ ^ 2 ≤ 4 * (γ * A_min - B_tilde) / γ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg γ)
        nlinarith
      have h_step2 : 4 * (γ_hi * A_lo - B_hi) / γ_hi ^ 2 ≤ 4 * (γ * A_lo - B_hi) / γ ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hγ_hi) (sq_pos_of_pos hγ_pos)]
        have h_diff : 4 * (γ * A_lo - B_hi) * γ_hi ^ 2 - 4 * (γ_hi * A_lo - B_hi) * γ ^ 2 =
            4 * (γ_hi - γ) * (γ * γ_hi * A_lo - (γ + γ_hi) * B_hi) := by ring
        have hA_nn : 0 ≤ A_lo := by
          have hB_nn : 0 ≤ B_hi := le_trans h_Bt_pos.le hB_le
          nlinarith
        have h_g1 : 2 * B_hi ≤ γ * A_lo := le_trans h2B (mul_le_mul_of_nonneg_right hγ1 hA_nn)
        have h_g2 : 2 * B_hi ≤ γ_hi * A_lo :=
          le_trans h2B (mul_le_mul_of_nonneg_right (le_trans hγ1 hγ2) hA_nn)
        have h_brack : 0 ≤ γ * γ_hi * A_lo - (γ + γ_hi) * B_hi := by nlinarith
        nlinarith
      exact le_trans h_step2 h_step1
    have hden_U : 0 < B_tilde + γ * U := by positivity
    have h_main : 3 * (q : ℝ) < 4 * (γ * A_min - B_tilde) / γ ^ 2 := by
      by_cases hq2 : q = 2
      · subst hq2
        have hl₁_eq : l₁ = (179 / 500 : ℝ) := by dsimp [l₁, θ]; norm_num
        have hl₂_eq : l₂ = (483 / 2000 : ℝ) := by dsimp [l₂, θ]; norm_num
        have hsq0_lo : (991 / 1000 : ℝ) ≤ Real.sqrt l₀ := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 991 / 1000)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hsq1_lo : (598 / 1000 : ℝ) ≤ Real.sqrt l₁ := by
          rw [hl₁_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 598 / 1000)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hsq1_hi : Real.sqrt l₁ ≤ (599 / 1000 : ℝ) := by
          rw [hl₁_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 599 / 1000)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hsq2_lo : (491 / 1000 : ℝ) ≤ Real.sqrt l₂ := by
          rw [hl₂_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 491 / 1000)]
          exact Real.sqrt_le_sqrt (by norm_num)
        let A_lo : ℝ := 991 / 1000 + 3 * (598 / 1000) + 3 * (491 / 1000)
        let B_hi : ℝ := 1 + 3 * (179 / 500) + 3 * (483 / 2000) +
          (1 - 991 / 1000) * (1 - 598 / 1000)
        let γ_lo : ℝ := 1 + 598 / 1000
        let γ_hi : ℝ := 1 + 599 / 1000
        have hA_le : A_lo ≤ A_min := by
          dsimp [A_lo, A_min]; linarith
        have hB_le : B_tilde ≤ B_hi := by
          dsimp [B_tilde, B_hi]; rw [hl₁_eq, hl₂_eq]
          have hmul : (1 - Real.sqrt l₀) * (Real.sqrt l₀ - Real.sqrt (179 / 500 : ℝ)) ≤
              (1 - 991 / 1000) * (1 - 598 / 1000) := by
            apply mul_le_mul (by linarith) (by rw [hl₁_eq] at hsq1_lo; linarith)
              (by rw [hl₁_eq] at hsq1_hi; linarith) (by norm_num)
          linarith
        have hle := h_mono_gam A_lo B_hi γ_lo γ_hi (by norm_num)
          (by dsimp [γ_lo, γ]; linarith) (by dsimp [γ_hi, γ]; linarith)
          hA_le hB_le (by dsimp [B_hi, γ_lo, A_lo]; norm_num)
        have hgt : (3 * ((2 : ℕ) : ℝ)) < 4 * (γ_hi * A_lo - B_hi) / γ_hi ^ 2 := by
          dsimp [γ_hi, A_lo, B_hi]; norm_num
        exact lt_of_lt_of_le hgt hle
      · have hq3 : 3 ≤ q := by omega
        let x : ℝ := (q : ℝ)
        have hx3 : (3 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hq3
        let u : ℝ := x - 3
        have hu_nn : 0 ≤ u := by dsimp [u]; linarith
        have hsq0_lo : (99 / 100 : ℝ) ≤ Real.sqrt l₀ := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 99 / 100)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hsq1_lo : 1 / x ≤ Real.sqrt l₁ := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / x)]
          apply Real.sqrt_le_sqrt
          dsimp [l₁, θ, x]
          rw [div_pow, one_pow, div_le_div_iff₀ (sq_pos_of_pos hq_pos) (pow_pos hq_pos 3)]
          have hid : (2 * (q : ℝ) * (483 / 500) - 1) * (q : ℝ) ^ 2 - (q : ℝ) ^ 3 =
              (q : ℝ) ^ 2 * ((233 / 250) * ((q : ℝ) - 3) + 449 / 250) := by ring
          nlinarith
        have hsq1_hi : Real.sqrt l₁ ≤ 7 / (5 * x) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 7 / (5 * x))]
          apply Real.sqrt_le_sqrt
          dsimp [l₁, θ, x]
          rw [div_pow, mul_pow, div_le_div_iff₀ (pow_pos hq_pos 3) (by positivity : 0 < (5 : ℝ) ^ 2 * (q : ℝ) ^ 2)]
          have hid : (7 : ℝ) ^ 2 * (q : ℝ) ^ 3 - (2 * (q : ℝ) * (483 / 500) - 1) * ((5 : ℝ) ^ 2 * (q : ℝ) ^ 2) =
              (q : ℝ) ^ 2 * ((7 / 10) * (q : ℝ) + 25) := by ring
          nlinarith
        have hsq2_lo : 49 / (50 * x) ≤ Real.sqrt l₂ := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 49 / (50 * x))]
          apply Real.sqrt_le_sqrt
          dsimp [l₂, θ, x]
          rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity : 0 < (50 : ℝ) ^ 2 * (q : ℝ) ^ 2) (sq_pos_of_pos hq_pos)]
          nlinarith
        let A_lo : ℝ := 99 / 100 + 3 * (x - 1) * (1 / x) + 3 * (x - 1) ^ 2 * (49 / (50 * x))
        let B_hi : ℝ := 1 + 3 * (x - 1) * l₁ + 3 * (x - 1) ^ 2 * l₂ + 1 / 100
        let γ_lo : ℝ := 1 + 1 / x
        let γ_hi : ℝ := 1 + 7 / (5 * x)
        have hA_le : A_lo ≤ A_min := by
          dsimp [A_lo, A_min, x]
          have h1 : 3 * ((q : ℝ) - 1) * (1 / (q : ℝ)) ≤ 3 * ((q : ℝ) - 1) * Real.sqrt l₁ :=
            mul_le_mul_of_nonneg_left hsq1_lo (by linarith)
          have h2 : 3 * ((q : ℝ) - 1) ^ 2 * (49 / (50 * (q : ℝ))) ≤
              3 * ((q : ℝ) - 1) ^ 2 * Real.sqrt l₂ :=
            mul_le_mul_of_nonneg_left hsq2_lo (by positivity)
          linarith
        have hB_le : B_tilde ≤ B_hi := by
          dsimp [B_tilde, B_hi, x]
          have h1x_pos : 0 ≤ Real.sqrt l₁ := Real.sqrt_nonneg l₁
          have hprod : (1 - Real.sqrt l₀) * (Real.sqrt l₀ - Real.sqrt l₁) ≤ (1 / 100) * 1 := by
            apply mul_le_mul (by linarith) (by linarith) _ (by norm_num)
            linarith [Real.sqrt_le_sqrt hl₁_le_l₀]
          linarith
        have h2B : 2 * B_hi ≤ γ_lo * A_lo := by
          have hx_ne : x ≠ 0 := ne_of_gt hq_pos
          have hx_cu_pos : 0 < 500 * x ^ 3 := by dsimp [x]; positivity
          suffices h_poly : 0 ≤ (γ_lo * A_lo - 2 * B_hi) * (500 * x ^ 3) by
            have hnn := nonneg_of_mul_nonneg_left h_poly hx_cu_pos
            linarith
          have hid : (γ_lo * A_lo - 2 * B_hi) * (500 * x ^ 3) =
              1470 * u ^ 4 + 14257 * u ^ 3 + 47958 * u ^ 2 + 67437 * u + 33558 := by
            dsimp [γ_lo, A_lo, B_hi, l₁, l₂, θ, u, x]
            field_simp [ne_of_gt hq_pos]
            ring
          rw [hid]
          positivity
        have hle := h_mono_gam A_lo B_hi γ_lo γ_hi (by dsimp [γ_lo, x]; positivity)
          (by dsimp [γ_lo, γ]; linarith) (by dsimp [γ_hi, γ]; linarith) hA_le hB_le h2B
        have hgt : 3 * x < 4 * (γ_hi * A_lo - B_hi) / γ_hi ^ 2 := by
          have hγ_hi_pos : 0 < γ_hi := by dsimp [γ_hi, x]; positivity
          rw [lt_div_iff₀ (sq_pos_of_pos hγ_hi_pos)]
          have hx_cu_pos : 0 < 12500 * x ^ 3 := by dsimp [x]; positivity
          suffices h_poly : 0 < (4 * (γ_hi * A_lo - B_hi) - 3 * x * γ_hi ^ 2) * (12500 * x ^ 3) by
            have hpos := pos_of_mul_pos_left h_poly hx_cu_pos.le
            linarith
          have hid : (4 * (γ_hi * A_lo - B_hi) - 3 * x * γ_hi ^ 2) * (12500 * x ^ 3) =
              109500 * u ^ 4 + 1124900 * u ^ 3 + 4002300 * u ^ 2 + 5758200 * u + 2606700 := by
            dsimp [γ_hi, A_lo, B_hi, l₁, l₂, θ, u, x]
            field_simp [ne_of_gt hq_pos]
            ring
          rw [hid]
          positivity
        exact lt_of_lt_of_le hgt hle
    exact ⟨h_main, lt_of_lt_of_le h_main (h_amgm A_min B_tilde γ U hγ_pos hden_U)⟩

/-- Spatial Hodge-star / Pfaffian dual `(m₁, m₂, m₃) ↦ (m₃, -m₂, m₁)` on `(ℤ / q ℤ)³`. -/
def wittenDyonDual {q : ℕ} (m : ZMod q × ZMod q × ZMod q) : ZMod q × ZMod q × ZMod q :=
  (m.2.2, -m.2.1, m.1)

/-- Time-reversal-symmetrized nonnegative real Witten–dyon sector weight
`Z_q(e, m) = ((1_{e = *m} + 1_{e = -*m}) / 2) ∈ {0, 1/2, 1}` on `(ℤ / q ℤ)³ × (ℤ / q ℤ)³`. -/
noncomputable def wittenDyonSectorWeight (q : ℕ) [DecidableEq (ZMod q)]
    (e m : ZMod q × ZMod q × ZMod q) : ℝ :=
  ((if e = wittenDyonDual m then (1 : ℝ) else 0) +
    (if e = -wittenDyonDual m then (1 : ℝ) else 0)) / 2

/-- **Theorem 8 (All-`q` Nonnegative Real Witten–Dyon Sector Counterexample, Twist-Basis Cosine
Negativity, and Chiral `q = 3` `261 / 468` Census)**:
For **every** center modulus `q ≥ 2`, `wittenDyonSectorWeight q` is everywhere nonnegative real,
time-reversal and magnetic-inversion invariant, normalized (`Z_q(0, 0) = 1`), and has **simultaneously
zero electric impurity at `m = 0` and zero magnetic impurity at `e = 0`** (`α_L = α_hat_L = 0`),
while its `(k, m)`-twist Fourier transform takes strictly negative values
`cos(2 π ⌊q / 2⌋ / q) < 0` (with `261` flat `+1` vs. `468` non-flat `-1/2` twist classes at `q = 3`). -/
public theorem all_q_nonnegative_witten_dyon_counterexample_and_fourier_sign_violation :
    (∀ (q : ℕ) [NeZero q], 2 ≤ q →
      (∀ e m : ZMod q × ZMod q × ZMod q,
        0 ≤ wittenDyonSectorWeight q e m ∧
        wittenDyonSectorWeight q (-e) m = wittenDyonSectorWeight q e m ∧
        wittenDyonSectorWeight q e (-m) = wittenDyonSectorWeight q e m) ∧
      wittenDyonSectorWeight q 0 0 = 1 ∧
      (∀ e : ZMod q × ZMod q × ZMod q, e ≠ 0 → wittenDyonSectorWeight q e 0 = 0) ∧
      (∑ e : ZMod q × ZMod q × ZMod q, wittenDyonSectorWeight q e 0) = 1 ∧
      (∀ m : ZMod q × ZMod q × ZMod q, m ≠ 0 → wittenDyonSectorWeight q 0 m = 0) ∧
      (∑ m : ZMod q × ZMod q × ZMod q, wittenDyonSectorWeight q 0 m) = 1 ∧
      Real.cos (2 * Real.pi * ((q / 2 : ℕ) : ℝ) / (q : ℝ)) < 0) ∧
    (Finset.card (Finset.filter
        (fun km : (ZMod 3 × ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3 × ZMod 3) =>
          km.1.1 * km.2.2.2 - km.1.2.1 * km.2.2.1 + km.1.2.2 * km.2.1 = 0)
        Finset.univ) = 261 ∧
      Finset.card (Finset.filter
        (fun km : (ZMod 3 × ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3 × ZMod 3) =>
          km.1.1 * km.2.2.2 - km.1.2.1 * km.2.2.1 + km.1.2.2 * km.2.1 ≠ 0)
        Finset.univ) = 468) := by
  refine ⟨?_, ?_⟩
  · intro q _ hq
    have h_dual_neg : ∀ m : ZMod q × ZMod q × ZMod q,
        wittenDyonDual (-m) = -wittenDyonDual m := by
      intro m
      unfold wittenDyonDual
      ext <;> simp
    have h_dual_zero : wittenDyonDual (0 : ZMod q × ZMod q × ZMod q) = 0 := by
      unfold wittenDyonDual; ext <;> simp
    have h_dual_eq_zero : ∀ m : ZMod q × ZMod q × ZMod q,
        wittenDyonDual m = 0 ↔ m = 0 := by
      intro m
      unfold wittenDyonDual
      rcases m with ⟨m1, m2, m3⟩
      constructor
      · intro h
        have h1 : m3 = 0 := congr_arg Prod.fst h
        have h2 : -m2 = 0 := congr_arg (Prod.fst ∘ Prod.snd) h
        have h3 : m1 = 0 := congr_arg (Prod.snd ∘ Prod.snd) h
        rw [h3, neg_eq_zero.mp h2, h1]
        rfl
      · intro h
        rw [h]
        exact h_dual_zero
    have h_sym : ∀ e m : ZMod q × ZMod q × ZMod q,
        0 ≤ wittenDyonSectorWeight q e m ∧
        wittenDyonSectorWeight q (-e) m = wittenDyonSectorWeight q e m ∧
        wittenDyonSectorWeight q e (-m) = wittenDyonSectorWeight q e m := by
      intro e m
      refine ⟨?_, ?_, ?_⟩
      · unfold wittenDyonSectorWeight; split_ifs <;> norm_num
      · unfold wittenDyonSectorWeight
        have h1 : (-e = wittenDyonDual m) ↔ (e = -wittenDyonDual m) := by
          constructor <;> (intro h; rw [← neg_inj] at h; simpa using h)
        have h2 : (-e = -wittenDyonDual m) ↔ (e = wittenDyonDual m) := neg_inj
        simp only [h1, h2]
        ring
      · unfold wittenDyonSectorWeight
        rw [h_dual_neg, neg_neg]
        ring
    have h00 : wittenDyonSectorWeight q 0 0 = 1 := by
      unfold wittenDyonSectorWeight
      simp [h_dual_zero]
    have he0 : ∀ e : ZMod q × ZMod q × ZMod q, e ≠ 0 → wittenDyonSectorWeight q e 0 = 0 := by
      intro e he
      unfold wittenDyonSectorWeight
      simp [h_dual_zero, he]
    have hsum_e : (∑ e : ZMod q × ZMod q × ZMod q, wittenDyonSectorWeight q e 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · exact h00
      · intro e _ he; exact he0 e he
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hm0 : ∀ m : ZMod q × ZMod q × ZMod q, m ≠ 0 → wittenDyonSectorWeight q 0 m = 0 := by
      intro m hm
      unfold wittenDyonSectorWeight
      have hd_ne : wittenDyonDual m ≠ 0 := fun h => hm ((h_dual_eq_zero m).mp h)
      have h1 : ¬ ((0 : ZMod q × ZMod q × ZMod q) = wittenDyonDual m) :=
        fun h => hd_ne h.symm
      have h2 : ¬ ((0 : ZMod q × ZMod q × ZMod q) = -wittenDyonDual m) :=
        fun h => hd_ne (neg_eq_zero.mp h.symm)
      simp [h1, h2]
    have hsum_m : (∑ m : ZMod q × ZMod q × ZMod q, wittenDyonSectorWeight q 0 m) = 1 := by
      rw [Finset.sum_eq_single 0]
      · exact h00
      · intro m _ hm; exact hm0 m hm
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hcos_neg : Real.cos (2 * Real.pi * ((q / 2 : ℕ) : ℝ) / (q : ℝ)) < 0 := by
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      by_cases hpar : q % 2 = 0
      · have hq_eq : q = 2 * (q / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar)).symm
        have hk_ne : ((q / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq_cast : (q : ℝ) = 2 * ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hq_eq
        have hangle : 2 * Real.pi * ((q / 2 : ℕ) : ℝ) / (q : ℝ) = Real.pi := by
          rw [hq_cast]
          field_simp [hk_ne]
        rw [hangle, Real.cos_pi]
        norm_num
      · let k := q / 2
        have hq_eq : q = 2 * k + 1 := by
          have h := Nat.div_add_mod q 2
          dsimp [k]; omega
        have hk1 : 1 ≤ k := by omega
        have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hq_cast : (q : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hq_eq
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        change Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ)) < 0
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · rw [lt_div_iff₀ hq_pos, hq_cast]
          nlinarith
        · rw [div_lt_iff₀ hq_pos, hq_cast]
          nlinarith
    exact ⟨h_sym, h00, he0, hsum_e, hm0, hsum_m, hcos_neg⟩
  · have h_flat : Finset.card (Finset.filter
        (fun km : (ZMod 3 × ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3 × ZMod 3) =>
          km.1.1 * km.2.2.2 - km.1.2.1 * km.2.2.1 + km.1.2.2 * km.2.1 = 0)
        Finset.univ) = 261 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      decide
    have h_nonflat : Finset.card (Finset.filter
        (fun km : (ZMod 3 × ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3 × ZMod 3) =>
          km.1.1 * km.2.2.2 - km.1.2.1 * km.2.2.1 + km.1.2.2 * km.2.1 ≠ 0)
        Finset.univ) = 468 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      decide
    exact ⟨h_flat, h_nonflat⟩

/-- **Theorem 9 (`2×`-Sharpened Complex-Disk KP–Cauchy Polymer Derivative Bound & Straight-Line
Marginal Bow-Off Counterexample vs. Curved Iso-Coupling Path Repair)**:
1. For all `0 < τ₀ < τ`, `0 ≤ θ_m ≤ (τ - τ₀) / 2`, and `t ∈ [0, 1]`, the differentiated Kotecký–Preiss
   tree-polymer series obeys `1 - (τ₀ + t θ_m) e^{-τ} > 0` and
   `θ_m e^{-τ} / (1 - (τ₀ + t θ_m) e^{-τ}) ≤ (2 τ / (τ - τ₀)) θ_m` (`2×` sharper than `4 τ / (τ - τ₀)`);
2. Under quadratic dim-6-to-marginal RG feedback `g_ren(g₄, η₆) = g₄ - c₆₆ η₆²`, straight-line bare
   interpolation between matched endpoints bows off the iso-coupling surface by
   `+t (1 - t) c₆₆ η_m²` (exceeding irrelevant `O(η_m / L²)` variation by `> 700×` at `L = 1000`),
   whereas the curved path `σ(t) = -t (1 - t) c₆₆ η_m²` keeps `g_ren ≡ g_*` identically for all `t`. -/
public theorem kp_cauchy_2x_polymer_derivative_and_iso_coupling_bowoff_repair :
    (∀ (τ₀ τ θ_m t : ℝ),
      0 < τ₀ → τ₀ < τ → 0 ≤ θ_m → θ_m ≤ (τ - τ₀) / 2 → 0 ≤ t → t ≤ 1 →
      0 < 1 - (τ₀ + t * θ_m) * Real.exp (-τ) ∧
      θ_m * Real.exp (-τ) / (1 - (τ₀ + t * θ_m) * Real.exp (-τ)) ≤
        (2 * τ / (τ - τ₀)) * θ_m) ∧
    (∀ (g_star c₆₆ η_m : ℝ),
      let g_ren := fun (g₄ η₆ : ℝ) => g₄ - c₆₆ * η₆ ^ 2
      let A₀ : ℝ × ℝ := (g_star, 0)
      let A₁ : ℝ × ℝ := (g_star + c₆₆ * η_m ^ 2, η_m)
      g_ren A₀.1 A₀.2 = g_star ∧
      g_ren A₁.1 A₁.2 = g_star ∧
      (∀ t : ℝ,
        g_ren ((1 - t) * A₀.1 + t * A₁.1) ((1 - t) * A₀.2 + t * A₁.2) - g_star =
          t * (1 - t) * c₆₆ * η_m ^ 2) ∧
      (∀ t : ℝ,
        let σ := -t * (1 - t) * c₆₆ * η_m ^ 2
        g_ren ((1 - t) * A₀.1 + t * A₁.1 + σ) ((1 - t) * A₀.2 + t * A₁.2) = g_star)) ∧
    700 * ((158 / (10 * 1000 ^ 2 : ℝ)) * (1 / 5)) <
      (3 / (4 * 10 : ℝ)) * (3 / 4) * (1 / 5) ^ 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro τ₀ τ θ_m t hτ₀ hτ hθ0 hθ_ub ht0 ht1
    have hτ_pos : 0 < τ := lt_trans hτ₀ hτ
    have hexp_ub : Real.exp (-τ) ≤ 1 / (1 + τ) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by linarith)
      linarith [Real.add_one_le_exp τ]
    have h_mid : τ₀ + t * θ_m ≤ (τ + τ₀) / 2 := by
      have htθ : t * θ_m ≤ 1 * ((τ - τ₀) / 2) :=
        mul_le_mul ht1 hθ_ub hθ0 zero_le_one
      linarith
    have h_sub_pos : 0 < 1 - (τ₀ + t * θ_m) * Real.exp (-τ) := by
      have h1 : (τ₀ + t * θ_m) * Real.exp (-τ) ≤ ((τ + τ₀) / 2) * (1 / (1 + τ)) :=
        mul_le_mul h_mid hexp_ub (Real.exp_pos _).le (by linarith)
      have h2 : ((τ + τ₀) / 2) * (1 / (1 + τ)) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith)]
        linarith
      linarith
    refine ⟨h_sub_pos, ?_⟩
    have h_ratio_le : Real.exp (-τ) / (1 - (τ₀ + t * θ_m) * Real.exp (-τ)) ≤
        2 * τ / (τ - τ₀) := by
      have h_den_lb : 1 - ((τ + τ₀) / 2) / (1 + τ) ≤ 1 - (τ₀ + t * θ_m) * Real.exp (-τ) := by
        have h1 : (τ₀ + t * θ_m) * Real.exp (-τ) ≤ ((τ + τ₀) / 2) * (1 / (1 + τ)) :=
          mul_le_mul h_mid hexp_ub (Real.exp_pos _).le (by linarith)
        rw [mul_one_div] at h1
        linarith
      have h_den_lb_pos : 0 < 1 - ((τ + τ₀) / 2) / (1 + τ) := by
        have h2 : ((τ + τ₀) / 2) / (1 + τ) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        linarith
      calc
        Real.exp (-τ) / (1 - (τ₀ + t * θ_m) * Real.exp (-τ))
            ≤ (1 / (1 + τ)) / (1 - (τ₀ + t * θ_m) * Real.exp (-τ)) :=
              div_le_div_of_nonneg_right hexp_ub h_sub_pos.le
        _ ≤ (1 / (1 + τ)) / (1 - ((τ + τ₀) / 2) / (1 + τ)) :=
              div_le_div_of_nonneg_left (by positivity) h_den_lb_pos h_den_lb
        _ = 2 / (2 + τ - τ₀) := by
              rw [div_eq_div_iff (ne_of_gt h_den_lb_pos) (ne_of_gt (by linarith : 0 < 2 + τ - τ₀))]
              field_simp [ne_of_gt (by linarith : 0 < 1 + τ)]
              ring
        _ ≤ 2 * τ / (τ - τ₀) := by
              rw [div_le_div_iff₀ (by linarith : 0 < 2 + τ - τ₀) (by linarith : 0 < τ - τ₀)]
              have hid : 2 * τ * (2 + τ - τ₀) - 2 * (τ - τ₀) =
                  2 * (τ + τ * (τ - τ₀) + τ₀) := by ring
              nlinarith
    have hmul := mul_le_mul_of_nonneg_right h_ratio_le hθ0
    simpa [mul_div_assoc, mul_comm] using hmul
  · intro g_star c₆₆ η_m
    dsimp only
    refine ⟨by ring, by ring, ?_, ?_⟩
    · intro t; ring
    · intro t; ring

/-! ## Section 4: Exact 4D `Lattice4DWilson` Plaquette–Link Curl Incidence Degrees, `216 L⁴` vs. `240 · 2⁴` Squared-Gram Trace Dichotomy, and Non-Perturbative Bochner–Witten Specific-Heat Identity -/

/-- Backward unit lattice shift `x - e_μ` on `Site4D L` (two-sided inverse to `shiftSite · μ`). -/
def unshiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  Function.update x μ (x μ - 1)

private lemma shiftSite_unshiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) :
    shiftSite (unshiftSite x μ) μ = x := by
  ext α
  unfold shiftSite unshiftSite
  by_cases h : α = μ
  · subst h; simp
  · simp [h]

private lemma unshiftSite_shiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) :
    unshiftSite (shiftSite x μ) μ = x := by
  ext α
  unfold shiftSite unshiftSite
  by_cases h : α = μ
  · subst h; simp
  · simp [h]

private lemma shiftSite_eq_iff {L : Fin 4 → ℕ} (y x : Site4D L) (μ : Fin 4) :
    shiftSite y μ = x ↔ y = unshiftSite x μ := by
  constructor
  · intro h; rw [← h, unshiftSite_shiftSite]
  · intro h; rw [h, shiftSite_unshiftSite]

/-- Oriented 4D hypercubic plaquette–link boundary/curl incidence matrix
`d₁ : Plaquette4D (fun _ => L) → Link4D (fun _ => L) → ℤ` matching the four oriented boundary
links of `Lattice4DWilson.plaquetteHolonomy`. -/
def plaquetteLinkIncidence {L : ℕ}
    (p : Plaquette4D (fun _ => L)) (e : Link4D (fun _ => L)) : ℤ :=
  (if e = (p.1.1, p.1.2.1) then 1 else 0) +
  (if e = (shiftSite p.1.1 p.1.2.1, p.1.2.2) then 1 else 0) -
  (if e = (shiftSite p.1.1 p.1.2.2, p.1.2.1) then 1 else 0) -
  (if e = (p.1.1, p.1.2.2) then 1 else 0)

private lemma sum_link_plaquetteLinkIncidence_mul {L : ℕ} [NeZero L]
    (p : Plaquette4D (fun _ => L)) (f : Link4D (fun _ => L) → ℤ) :
    ∑ e : Link4D (fun _ => L), plaquetteLinkIncidence p e * f e =
      f (p.1.1, p.1.2.1) + f (shiftSite p.1.1 p.1.2.1, p.1.2.2) -
        f (shiftSite p.1.1 p.1.2.2, p.1.2.1) - f (p.1.1, p.1.2.2) := by
  have hpt : ∀ e : Link4D (fun _ => L),
      plaquetteLinkIncidence p e * f e =
        (if e = (p.1.1, p.1.2.1) then f (p.1.1, p.1.2.1) else 0) +
        (if e = (shiftSite p.1.1 p.1.2.1, p.1.2.2) then f (shiftSite p.1.1 p.1.2.1, p.1.2.2) else 0) -
        (if e = (shiftSite p.1.1 p.1.2.2, p.1.2.1) then f (shiftSite p.1.1 p.1.2.2, p.1.2.1) else 0) -
        (if e = (p.1.1, p.1.2.2) then f (p.1.1, p.1.2.2) else 0) := by
    intro e
    unfold plaquetteLinkIncidence
    have h1 : (if e = (p.1.1, p.1.2.1) then (1 : ℤ) else 0) * f e =
        if e = (p.1.1, p.1.2.1) then f (p.1.1, p.1.2.1) else 0 := by split_ifs with h <;> simp [h]
    have h2 : (if e = (shiftSite p.1.1 p.1.2.1, p.1.2.2) then (1 : ℤ) else 0) * f e =
        if e = (shiftSite p.1.1 p.1.2.1, p.1.2.2) then f (shiftSite p.1.1 p.1.2.1, p.1.2.2) else 0 := by
      split_ifs with h <;> simp [h]
    have h3 : (if e = (shiftSite p.1.1 p.1.2.2, p.1.2.1) then (1 : ℤ) else 0) * f e =
        if e = (shiftSite p.1.1 p.1.2.2, p.1.2.1) then f (shiftSite p.1.1 p.1.2.2, p.1.2.1) else 0 := by
      split_ifs with h <;> simp [h]
    have h4 : (if e = (p.1.1, p.1.2.2) then (1 : ℤ) else 0) * f e =
        if e = (p.1.1, p.1.2.2) then f (p.1.1, p.1.2.2) else 0 := by split_ifs with h <;> simp [h]
    linarith
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

/-- Canonical decomposition of `Plaquette4D (fun _ => L)` into base site and oriented plane. -/
def plaquetteSitePlaneEquiv (L : ℕ) :
    Plaquette4D (fun _ => L) ≃
      Site4D (fun _ => L) × { μν : Fin 4 × Fin 4 // μν.1 < μν.2 } where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv p := by rcases p with ⟨⟨x, μ, ν⟩, h⟩; rfl
  right_inv q := by rcases q with ⟨x, ⟨⟨μ, ν⟩, h⟩⟩; rfl

private lemma sum_plaquette_plaquetteLinkIncidence_mul {L : ℕ} [NeZero L]
    (e : Link4D (fun _ => L)) (g : Plaquette4D (fun _ => L) → ℤ) :
    ∑ p : Plaquette4D (fun _ => L), plaquetteLinkIncidence p e * g p =
      ∑ μν : { q : Fin 4 × Fin 4 // q.1 < q.2 },
        ((if e.2 = μν.1.1 then
            g ⟨(e.1, μν.1), μν.2⟩ - g ⟨(unshiftSite e.1 μν.1.2, μν.1), μν.2⟩
          else 0) +
         (if e.2 = μν.1.2 then
            g ⟨(unshiftSite e.1 μν.1.1, μν.1), μν.2⟩ - g ⟨(e.1, μν.1), μν.2⟩
          else 0)) := by
  rw [← Equiv.sum_comp (plaquetteSitePlaneEquiv L).symm]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro μν _
  rcases e with ⟨x, κ⟩
  rcases μν with ⟨⟨μ, ν⟩, hμν⟩
  dsimp [plaquetteSitePlaneEquiv]
  have hpt : ∀ y : Site4D (fun _ => L),
      plaquetteLinkIncidence ⟨(y, μ, ν), hμν⟩ (x, κ) * g ⟨(y, μ, ν), hμν⟩ =
        (if κ = μ then (if y = x then g ⟨(x, μ, ν), hμν⟩ else 0) else 0) +
        (if κ = ν then (if y = unshiftSite x μ then g ⟨(unshiftSite x μ, μ, ν), hμν⟩ else 0) else 0) -
        (if κ = μ then (if y = unshiftSite x ν then g ⟨(unshiftSite x ν, μ, ν), hμν⟩ else 0) else 0) -
        (if κ = ν then (if y = x then g ⟨(x, μ, ν), hμν⟩ else 0) else 0) := by
    intro y
    unfold plaquetteLinkIncidence
    dsimp only
    have h1 : (if ((x, κ) : Link4D (fun _ => L)) = (y, μ) then (1 : ℤ) else 0) * g ⟨(y, μ, ν), hμν⟩ =
        if κ = μ then (if y = x then g ⟨(x, μ, ν), hμν⟩ else 0) else 0 := by
      by_cases hκ : κ = μ
      · subst hκ
        by_cases hy : y = x
        · subst hy; simp
        · have hne : ¬ (((x, κ) : Link4D (fun _ => L)) = (y, κ)) := by
            intro h; exact hy (Prod.mk.inj h).1.symm
          simp [hy, hne]
      · have hne : ¬ (((x, κ) : Link4D (fun _ => L)) = (y, μ)) := by
          intro h; exact hκ (Prod.mk.inj h).2
        simp [hκ, hne]
    have h2 : (if ((x, κ) : Link4D (fun _ => L)) = (shiftSite y μ, ν) then (1 : ℤ) else 0) *
        g ⟨(y, μ, ν), hμν⟩ =
        if κ = ν then (if y = unshiftSite x μ then g ⟨(unshiftSite x μ, μ, ν), hμν⟩ else 0) else 0 := by
      by_cases hκ : κ = ν
      · subst hκ
        by_cases hy : y = unshiftSite x μ
        · subst hy; simp [shiftSite_unshiftSite]
        · have hne : ¬ (((x, κ) : Link4D (fun _ => L)) = (shiftSite y μ, κ)) := by
            intro h
            have hs : shiftSite y μ = x := (Prod.mk.inj h).1.symm
            exact hy ((shiftSite_eq_iff y x μ).mp hs)
          simp [hy, hne]
      · have hne : ¬ (((x, κ) : Link4D (fun _ => L)) = (shiftSite y μ, ν)) := by
          intro h; exact hκ (Prod.mk.inj h).2
        simp [hκ, hne]
    have h3 : (if ((x, κ) : Link4D (fun _ => L)) = (shiftSite y ν, μ) then (1 : ℤ) else 0) *
        g ⟨(y, μ, ν), hμν⟩ =
        if κ = μ then (if y = unshiftSite x ν then g ⟨(unshiftSite x ν, μ, ν), hμν⟩ else 0) else 0 := by
      by_cases hκ : κ = μ
      · subst hκ
        by_cases hy : y = unshiftSite x ν
        · subst hy; simp [shiftSite_unshiftSite]
        · have hne : ¬ (((x, κ) : Link4D (fun _ => L)) = (shiftSite y ν, κ)) := by
            intro h
            have hs : shiftSite y ν = x := (Prod.mk.inj h).1.symm
            exact hy ((shiftSite_eq_iff y x ν).mp hs)
          simp [hy, hne]
      · have hne : ¬ (((x, κ) : Link4D (fun _ => L)) = (shiftSite y ν, μ)) := by
          intro h; exact hκ (Prod.mk.inj h).2
        simp [hκ, hne]
    have h4 : (if ((x, κ) : Link4D (fun _ => L)) = (y, ν) then (1 : ℤ) else 0) * g ⟨(y, μ, ν), hμν⟩ =
        if κ = ν then (if y = x then g ⟨(x, μ, ν), hμν⟩ else 0) else 0 := by
      by_cases hκ : κ = ν
      · subst hκ
        by_cases hy : y = x
        · subst hy; simp
        · have hne : ¬ (((x, κ) : Link4D (fun _ => L)) = (y, κ)) := by
            intro h; exact hy (Prod.mk.inj h).1.symm
          simp [hy, hne]
      · have hne : ¬ (((x, κ) : Link4D (fun _ => L)) = (y, ν)) := by
          intro h; exact hκ (Prod.mk.inj h).2
        simp [hκ, hne]
    linarith
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  by_cases h1 : κ = μ <;> by_cases h2 : κ = ν
  · exfalso; rw [← h1, ← h2] at hμν; exact lt_irrefl κ hμν
  · subst h1
    simp [h2]
  · subst h2
    simp [h1]
  · simp [h1, h2]

private lemma zmod_one_ne_zero_of_two_le {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact one_ne_zero

private lemma zmod_two_ne_zero_of_three_le {L : ℕ} (hL : 3 ≤ L) : (2 : ZMod L) ≠ 0 := by
  have : NeZero L := ⟨by omega⟩
  intro h
  have hv := congr_arg ZMod.val h
  rw [ZMod.val_zero] at hv
  have h2 : ((2 : ℕ) : ZMod L).val = 2 := ZMod.val_natCast_of_lt (by omega)
  exact absurd (h2.symm.trans hv) (by decide)

private lemma shiftSite_ne_self_of_two_le {L : ℕ} (hL : 2 ≤ L)
    (x : Site4D (fun _ => L)) (μ : Fin 4) : shiftSite x μ ≠ x := by
  intro h
  have hμ := congr_fun h μ
  simp only [shiftSite, Function.update_self] at hμ
  have h1 : (1 : ZMod L) = 0 := by
    have := congr_arg (fun z => z - x μ) hμ
    simpa using this
  exact zmod_one_ne_zero_of_two_le hL h1

private lemma unshiftSite_ne_self_of_two_le {L : ℕ} (hL : 2 ≤ L)
    (x : Site4D (fun _ => L)) (μ : Fin 4) : unshiftSite x μ ≠ x := by
  intro h
  have hs := congr_arg (fun y => shiftSite y μ) h
  rw [shiftSite_unshiftSite] at hs
  exact shiftSite_ne_self_of_two_le hL x μ hs.symm

private lemma card_site4d (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (fun _ => L)) = L ^ 4 := by
  simp [Site4D, ZMod.card]

private lemma card_plaquette4d (L : ℕ) [NeZero L] :
    Fintype.card (Plaquette4D (fun _ => L)) = 6 * L ^ 4 := by
  rw [Fintype.card_congr (plaquetteSitePlaneEquiv L), Fintype.card_prod, card_site4d]
  have h6 : Fintype.card { μν : Fin 4 × Fin 4 // μν.1 < μν.2 } = 6 := by decide
  rw [h6]
  ring

/-- **Theorem 10 (Exact 4D `Lattice4DWilson` Plaquette–Link Exterior Derivative `d₁ ∘ d₀ = 0` and
Incidence Degrees `4`, `6`, `24 L⁴`)**:
Directly on `Lattice4DWilson` (`Site4D`, `Link4D`, `Plaquette4D`, `shiftSite`):
1. `d₁ ∘ d₀ = 0`: for every 0-cochain `φ : Site4D (fun _ => L) → ℤ` and every plaquette `p`,
   `∑_e d₁(p, e) (φ(e.1 + e_{e.2}) - φ(e.1)) = 0`;
2. For every `L ≥ 2`, every plaquette `p` has `∑_e d₁(p, e)² = 4`, every link `e` belongs to `6`
   plaquettes (`∑_p d₁(p, e)² = 6`), and `∑_p ∑_e d₁(p, e)² = 24 L⁴`. -/
public theorem lattice4d_plaquette_link_incidence_degrees :
    (∀ (L : ℕ) [NeZero L] (φ : Site4D (fun _ => L) → ℤ) (p : Plaquette4D (fun _ => L)),
      ∑ e : Link4D (fun _ => L),
        plaquetteLinkIncidence p e * (φ (shiftSite e.1 e.2) - φ e.1) = 0) ∧
    (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      (∀ p : Plaquette4D (fun _ => L),
        ∑ e : Link4D (fun _ => L), (plaquetteLinkIncidence p e) ^ 2 = 4) ∧
      (∀ e : Link4D (fun _ => L),
        ∑ p : Plaquette4D (fun _ => L), (plaquetteLinkIncidence p e) ^ 2 = 6) ∧
      (∑ p : Plaquette4D (fun _ => L),
        ∑ e : Link4D (fun _ => L), (plaquetteLinkIncidence p e) ^ 2) = 24 * (L : ℤ) ^ 4) := by
  refine ⟨?_, ?_⟩
  · intro L _ φ p
    rw [sum_link_plaquetteLinkIncidence_mul]
    dsimp only
    rw [shiftSite_comm p.1.1 p.1.2.1 p.1.2.2]
    ring
  · intro L _ hL
    have hp_deg : ∀ p : Plaquette4D (fun _ => L),
        ∑ e : Link4D (fun _ => L), (plaquetteLinkIncidence p e) ^ 2 = 4 := by
      intro p
      rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
      have hμ_ne_ν : μ ≠ ν := ne_of_lt hμν
      have hrew : ∀ e : Link4D (fun _ => L),
          (plaquetteLinkIncidence ⟨(x, μ, ν), hμν⟩ e) ^ 2 =
            plaquetteLinkIncidence ⟨(x, μ, ν), hμν⟩ e *
              plaquetteLinkIncidence ⟨(x, μ, ν), hμν⟩ e := fun _ => sq _
      simp_rw [hrew]
      rw [sum_link_plaquetteLinkIncidence_mul]
      unfold plaquetteLinkIncidence
      dsimp only
      have hAC : ((x, μ) : Link4D (fun _ => L)) ≠ (shiftSite x ν, μ) := by
        intro h; exact shiftSite_ne_self_of_two_le hL x ν (Prod.mk.inj h).1.symm
      have hBD : ((shiftSite x μ, ν) : Link4D (fun _ => L)) ≠ (x, ν) := by
        intro h; exact shiftSite_ne_self_of_two_le hL x μ (Prod.mk.inj h).1
      have hAB : ((x, μ) : Link4D (fun _ => L)) ≠ (shiftSite x μ, ν) := by
        intro h; exact hμ_ne_ν (Prod.mk.inj h).2
      have hAD : ((x, μ) : Link4D (fun _ => L)) ≠ (x, ν) := by
        intro h; exact hμ_ne_ν (Prod.mk.inj h).2
      have hBC : ((shiftSite x μ, ν) : Link4D (fun _ => L)) ≠ (shiftSite x ν, μ) := by
        intro h; exact hμ_ne_ν.symm (Prod.mk.inj h).2
      have hCD : ((shiftSite x ν, μ) : Link4D (fun _ => L)) ≠ (x, ν) := by
        intro h; exact hμ_ne_ν (Prod.mk.inj h).2
      simp [hAC, hAC.symm, hBD, hBD.symm, hAB, hAB.symm, hAD, hAD.symm, hBC, hBC.symm, hCD, hCD.symm]
    have he_deg : ∀ e : Link4D (fun _ => L),
        ∑ p : Plaquette4D (fun _ => L), (plaquetteLinkIncidence p e) ^ 2 = 6 := by
      intro e
      rcases e with ⟨x, κ⟩
      have hrew : ∀ p : Plaquette4D (fun _ => L),
          (plaquetteLinkIncidence p (x, κ)) ^ 2 =
            plaquetteLinkIncidence p (x, κ) * plaquetteLinkIncidence p (x, κ) := fun _ => sq _
      simp_rw [hrew]
      rw [sum_plaquette_plaquetteLinkIncidence_mul]
      have h_plane : ∀ μν : { q : Fin 4 × Fin 4 // q.1 < q.2 },
          ((if κ = μν.1.1 then
              plaquetteLinkIncidence ⟨(x, μν.1), μν.2⟩ (x, κ) -
                plaquetteLinkIncidence ⟨(unshiftSite x μν.1.2, μν.1), μν.2⟩ (x, κ)
            else 0) +
           (if κ = μν.1.2 then
              plaquetteLinkIncidence ⟨(unshiftSite x μν.1.1, μν.1), μν.2⟩ (x, κ) -
                plaquetteLinkIncidence ⟨(x, μν.1), μν.2⟩ (x, κ)
            else 0)) =
            (if κ = μν.1.1 then (2 : ℤ) else 0) + (if κ = μν.1.2 then (2 : ℤ) else 0) := by
        intro μν
        rcases μν with ⟨⟨μ, ν⟩, hμν⟩
        have hne : μ ≠ ν := ne_of_lt hμν
        dsimp only
        by_cases h1 : κ = μ
        · subst h1
          have h2 : κ ≠ ν := hne
          unfold plaquetteLinkIncidence
          dsimp only
          have hs_ne : x ≠ shiftSite x ν := (shiftSite_ne_self_of_two_le hL x ν).symm
          have hu_ne : x ≠ unshiftSite x ν := (unshiftSite_ne_self_of_two_le hL x ν).symm
          have hAB : ((x, κ) : Link4D (fun _ => L)) ≠ (shiftSite x κ, ν) := fun h => hne (Prod.mk.inj h).2
          have hAC : ((x, κ) : Link4D (fun _ => L)) ≠ (shiftSite x ν, κ) := fun h => hs_ne (Prod.mk.inj h).1
          have hAD : ((x, κ) : Link4D (fun _ => L)) ≠ (x, ν) := fun h => hne (Prod.mk.inj h).2
          have hUA : ((x, κ) : Link4D (fun _ => L)) ≠ (unshiftSite x ν, κ) := fun h => hu_ne (Prod.mk.inj h).1
          have hUB : ((x, κ) : Link4D (fun _ => L)) ≠ (shiftSite (unshiftSite x ν) κ, ν) :=
            fun h => hne (Prod.mk.inj h).2
          have hUD : ((x, κ) : Link4D (fun _ => L)) ≠ (unshiftSite x ν, ν) := fun h => hne (Prod.mk.inj h).2
          simp [h2, shiftSite_unshiftSite, hAB, hAC, hAD, hUA, hUB, hUD]
        · by_cases h2 : κ = ν
          · subst h2
            unfold plaquetteLinkIncidence
            dsimp only
            have hs_ne : x ≠ shiftSite x μ := (shiftSite_ne_self_of_two_le hL x μ).symm
            have hu_ne : x ≠ unshiftSite x μ := (unshiftSite_ne_self_of_two_le hL x μ).symm
            have hA1 : ((x, κ) : Link4D (fun _ => L)) ≠ (x, μ) := fun h => hne.symm (Prod.mk.inj h).2
            have hB1 : ((x, κ) : Link4D (fun _ => L)) ≠ (shiftSite x μ, κ) := fun h => hs_ne (Prod.mk.inj h).1
            have hC1 : ((x, κ) : Link4D (fun _ => L)) ≠ (shiftSite x κ, μ) := fun h => hne.symm (Prod.mk.inj h).2
            have hUA : ((x, κ) : Link4D (fun _ => L)) ≠ (unshiftSite x μ, μ) := fun h => hne.symm (Prod.mk.inj h).2
            have hUC : ((x, κ) : Link4D (fun _ => L)) ≠ (shiftSite (unshiftSite x μ) κ, μ) :=
              fun h => hne.symm (Prod.mk.inj h).2
            have hUD : ((x, κ) : Link4D (fun _ => L)) ≠ (unshiftSite x μ, κ) := fun h => hu_ne (Prod.mk.inj h).1
            simp [h1, shiftSite_unshiftSite, hA1, hB1, hC1, hUA, hUC, hUD]
          · simp [h1, h2]
      simp_rw [h_plane]
      fin_cases κ <;> decide
    have h_tot : (∑ p : Plaquette4D (fun _ => L),
        ∑ e : Link4D (fun _ => L), (plaquetteLinkIncidence p e) ^ 2) = 24 * (L : ℤ) ^ 4 := by
      simp_rw [hp_deg]
      rw [Finset.sum_const, Finset.card_univ, card_plaquette4d L]
      ring
    exact ⟨hp_deg, he_deg, h_tot⟩

private lemma sum_sq_gram_comm {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℤ) :
    (∑ a₁ : α, ∑ a₂ : α, (∑ b : β, M a₁ b * M a₂ b) ^ 2) =
    (∑ b₁ : β, ∑ b₂ : β, (∑ a : α, M a b₁ * M a b₂) ^ 2) := by
  have hL : (∑ a₁ : α, ∑ a₂ : α, (∑ b : β, M a₁ b * M a₂ b) ^ 2) =
      ∑ a : α × α, ∑ b : β × β, (M a.1 b.1 * M a.2 b.1) * (M a.1 b.2 * M a.2 b.2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a₁ _
    apply Finset.sum_congr rfl; intro a₂ _
    rw [Fintype.sum_prod_type]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hR : (∑ b₁ : β, ∑ b₂ : β, (∑ a : α, M a b₁ * M a b₂) ^ 2) =
      ∑ b : β × β, ∑ a : α × α, (M a.1 b.1 * M a.1 b.2) * (M a.2 b.1 * M a.2 b.2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₁ _
    apply Finset.sum_congr rfl; intro b₂ _
    rw [Fintype.sum_prod_type]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  ring

private lemma plaquetteLinkIncidence_eq_zero_of_ne {L : ℕ}
    (p : Plaquette4D (fun _ => L)) (z : Site4D (fun _ => L)) {κ : Fin 4}
    (h1 : κ ≠ p.1.2.1) (h2 : κ ≠ p.1.2.2) :
    plaquetteLinkIncidence p (z, κ) = 0 := by
  unfold plaquetteLinkIncidence
  have ha : ¬ (((z, κ) : Link4D (fun _ => L)) = (p.1.1, p.1.2.1)) :=
    fun h => h1 (Prod.mk.inj h).2
  have hb : ¬ (((z, κ) : Link4D (fun _ => L)) = (shiftSite p.1.1 p.1.2.1, p.1.2.2)) :=
    fun h => h2 (Prod.mk.inj h).2
  have hc : ¬ (((z, κ) : Link4D (fun _ => L)) = (shiftSite p.1.1 p.1.2.2, p.1.2.1)) :=
    fun h => h1 (Prod.mk.inj h).2
  have hd : ¬ (((z, κ) : Link4D (fun _ => L)) = (p.1.1, p.1.2.2)) :=
    fun h => h2 (Prod.mk.inj h).2
  simp [ha, hb, hc, hd]

private lemma plaquetteLinkIncidence_first_dir {L : ℕ}
    (y z : Site4D (fun _ => L)) {μ ν : Fin 4} (hμν : μ < ν) :
    plaquetteLinkIncidence ⟨(y, μ, ν), hμν⟩ (z, μ) =
      (if z = y then 1 else 0) - (if z = shiftSite y ν then 1 else 0) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  unfold plaquetteLinkIncidence
  dsimp only
  have hb : ¬ (((z, μ) : Link4D (fun _ => L)) = (shiftSite y μ, ν)) :=
    fun h => hne (Prod.mk.inj h).2
  have hd : ¬ (((z, μ) : Link4D (fun _ => L)) = (y, ν)) :=
    fun h => hne (Prod.mk.inj h).2
  have ha : (((z, μ) : Link4D (fun _ => L)) = (y, μ)) ↔ z = y := by
    constructor
    · exact fun h => (Prod.mk.inj h).1
    · exact fun h => by rw [h]
  have hc : (((z, μ) : Link4D (fun _ => L)) = (shiftSite y ν, μ)) ↔ z = shiftSite y ν := by
    constructor
    · exact fun h => (Prod.mk.inj h).1
    · exact fun h => by rw [h]
  simp only [hb, hd, ha, hc, ↓reduceIte]
  ring

private lemma plaquetteLinkIncidence_second_dir {L : ℕ}
    (y z : Site4D (fun _ => L)) {μ ν : Fin 4} (hμν : μ < ν) :
    plaquetteLinkIncidence ⟨(y, μ, ν), hμν⟩ (z, ν) =
      (if z = shiftSite y μ then 1 else 0) - (if z = y then 1 else 0) := by
  have hne : ν ≠ μ := (ne_of_lt hμν).symm
  unfold plaquetteLinkIncidence
  dsimp only
  have ha : ¬ (((z, ν) : Link4D (fun _ => L)) = (y, μ)) :=
    fun h => hne (Prod.mk.inj h).2
  have hc : ¬ (((z, ν) : Link4D (fun _ => L)) = (shiftSite y ν, μ)) :=
    fun h => hne (Prod.mk.inj h).2
  have hb : (((z, ν) : Link4D (fun _ => L)) = (shiftSite y μ, ν)) ↔ z = shiftSite y μ := by
    constructor
    · exact fun h => (Prod.mk.inj h).1
    · exact fun h => by rw [h]
  have hd : (((z, ν) : Link4D (fun _ => L)) = (y, ν)) ↔ z = y := by
    constructor
    · exact fun h => (Prod.mk.inj h).1
    · exact fun h => by rw [h]
  simp only [ha, hc, hb, hd, ↓reduceIte]
  ring

private lemma shiftSite_ne_of_apply_eq {L : ℕ} (hL : 2 ≤ L)
    {x y : Site4D (fun _ => L)} {τ : Fin 4} (hy : y τ = x τ) :
    shiftSite x τ ≠ y := by
  intro h
  have hτ := congr_fun h τ
  simp only [shiftSite, Function.update_self, hy] at hτ
  have h1 : (1 : ZMod L) = 0 := by
    calc (1 : ZMod L) = (x τ + 1) - x τ := by ring
      _ = x τ - x τ := by rw [hτ]
      _ = 0 := sub_self _
  exact zmod_one_ne_zero_of_two_le hL h1

private lemma unshiftSite_ne_of_apply_eq {L : ℕ} (hL : 2 ≤ L)
    {x y : Site4D (fun _ => L)} {τ : Fin 4} (hy : y τ = x τ) :
    unshiftSite x τ ≠ y := by
  intro h
  have hτ := congr_fun h τ
  simp only [unshiftSite, Function.update_self, hy] at hτ
  have h1 : (1 : ZMod L) = 0 := by
    calc (1 : ZMod L) = x τ - (x τ - 1) := by ring
      _ = x τ - x τ := by rw [hτ]
      _ = 0 := sub_self _
  exact zmod_one_ne_zero_of_two_le hL h1

private lemma shiftSite_eq_unshiftSite_iff {L : ℕ}
    (x : Site4D (fun _ => L)) (τ : Fin 4) :
    shiftSite x τ = unshiftSite x τ ↔ (2 : ZMod L) = 0 := by
  constructor
  · intro h
    have hτ := congr_fun h τ
    simp only [shiftSite, unshiftSite, Function.update_self] at hτ
    calc (2 : ZMod L) = (x τ + 1) - (x τ - 1) := by ring
      _ = (x τ - 1) - (x τ - 1) := by rw [hτ]
      _ = 0 := sub_self _
  · intro h2
    ext α
    unfold shiftSite unshiftSite
    by_cases hα : α = τ
    · subst hα
      simp only [Function.update_self]
      apply sub_eq_zero.mp
      calc (x α + 1) - (x α - 1) = (2 : ZMod L) := by ring
        _ = 0 := h2
    · simp [hα]

private lemma sum_plaquette_incidence_mul_of_lt {L : ℕ} [NeZero L]
    (z₁ z₂ : Site4D (fun _ => L)) {μ ν : Fin 4} (hμν : μ < ν) :
    ∑ p : Plaquette4D (fun _ => L),
      plaquetteLinkIncidence p (z₁, μ) * plaquetteLinkIncidence p (z₂, ν) =
    plaquetteLinkIncidence ⟨(z₁, μ, ν), hμν⟩ (z₂, ν) -
      plaquetteLinkIncidence ⟨(unshiftSite z₁ ν, μ, ν), hμν⟩ (z₂, ν) := by
  rw [sum_plaquette_plaquetteLinkIncidence_mul]
  rw [Finset.sum_eq_single ⟨(μ, ν), hμν⟩]
  · dsimp only
    simp [ne_of_lt hμν]
  · intro q _ hq
    rcases q with ⟨⟨α, β⟩, hαβ⟩
    dsimp only
    by_cases h1 : μ = α
    · subst h1
      have h2 : μ ≠ β := ne_of_lt hαβ
      have hβν : ν ≠ β := by
        intro hEq
        subst hEq
        exact hq rfl
      have hνα : ν ≠ μ := (ne_of_lt hμν).symm
      simp only [↓reduceIte, h2, add_zero]
      rw [plaquetteLinkIncidence_eq_zero_of_ne _ z₂ hνα hβν,
          plaquetteLinkIncidence_eq_zero_of_ne _ z₂ hνα hβν, sub_self]
    · by_cases h2 : μ = β
      · subst h2
        have hνβ : ν ≠ μ := (ne_of_lt hμν).symm
        have hνα : ν ≠ α := (ne_of_lt (lt_trans hαβ hμν)).symm
        simp only [h1, ↓reduceIte, zero_add]
        rw [plaquetteLinkIncidence_eq_zero_of_ne _ z₂ hνα hνβ,
            plaquetteLinkIncidence_eq_zero_of_ne _ z₂ hνα hνβ, sub_self]
      · simp [h1, h2]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma sum_plaquette_incidence_mul_shift_perp {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (x : Site4D (fun _ => L)) {κ τ : Fin 4} (hκτ : κ ≠ τ) :
    ∑ p : Plaquette4D (fun _ => L),
      plaquetteLinkIncidence p (x, κ) * plaquetteLinkIncidence p (shiftSite x τ, κ) =
    if (2 : ZMod L) = 0 then -2 else -1 := by
  rw [sum_plaquette_plaquetteLinkIncidence_mul]
  rcases lt_or_gt_of_ne hκτ with hlt | hgt
  · rw [Finset.sum_eq_single ⟨(κ, τ), hlt⟩]
    · dsimp only
      simp only [↓reduceIte, hκτ, add_zero]
      rw [plaquetteLinkIncidence_first_dir _ _ hlt, plaquetteLinkIncidence_first_dir _ _ hlt]
      rw [shiftSite_unshiftSite]
      have hne_self : shiftSite x τ ≠ x := shiftSite_ne_self_of_two_le hL x τ
      simp only [hne_self, ↓reduceIte, shiftSite_eq_unshiftSite_iff]
      split_ifs <;> norm_num
    · intro q _ hq
      rcases q with ⟨⟨α, β⟩, hαβ⟩
      dsimp only
      by_cases h1 : κ = α
      · subst h1
        have h2 : κ ≠ β := ne_of_lt hαβ
        have hτβ : τ ≠ β := by
          intro hEq; subst hEq; exact hq rfl
        simp only [↓reduceIte, h2, add_zero]
        rw [plaquetteLinkIncidence_first_dir _ _ hαβ, plaquetteLinkIncidence_first_dir _ _ hαβ,
            shiftSite_unshiftSite]
        have ha : shiftSite x τ ≠ x := shiftSite_ne_self_of_two_le hL x τ
        have hb : shiftSite x τ ≠ shiftSite x β :=
          shiftSite_ne_of_apply_eq hL (by unfold shiftSite; simp [hτβ])
        have hc : shiftSite x τ ≠ unshiftSite x β :=
          shiftSite_ne_of_apply_eq hL (by unfold unshiftSite; simp [hτβ])
        simp [ha, hb, hc]
      · by_cases h2 : κ = β
        · subst h2
          have hτα : τ ≠ α := (ne_of_lt (lt_trans hαβ hlt)).symm
          simp only [h1, ↓reduceIte, zero_add]
          rw [plaquetteLinkIncidence_second_dir _ _ hαβ, plaquetteLinkIncidence_second_dir _ _ hαβ,
              shiftSite_unshiftSite]
          have ha : shiftSite x τ ≠ x := shiftSite_ne_self_of_two_le hL x τ
          have hb : shiftSite x τ ≠ shiftSite x α :=
            shiftSite_ne_of_apply_eq hL (by unfold shiftSite; simp [hτα])
          have hc : shiftSite x τ ≠ unshiftSite x α :=
            shiftSite_ne_of_apply_eq hL (by unfold unshiftSite; simp [hτα])
          simp [ha, hb, hc]
        · simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨(τ, κ), hgt⟩]
    · dsimp only
      simp only [hκτ, ↓reduceIte, zero_add]
      rw [plaquetteLinkIncidence_second_dir _ _ hgt, plaquetteLinkIncidence_second_dir _ _ hgt]
      rw [shiftSite_unshiftSite]
      have hne_self : shiftSite x τ ≠ x := shiftSite_ne_self_of_two_le hL x τ
      simp only [hne_self, ↓reduceIte, shiftSite_eq_unshiftSite_iff]
      split_ifs <;> norm_num
    · intro q _ hq
      rcases q with ⟨⟨α, β⟩, hαβ⟩
      dsimp only
      by_cases h1 : κ = α
      · subst h1
        have h2 : κ ≠ β := ne_of_lt hαβ
        have hτβ : τ ≠ β := ne_of_lt (lt_trans hgt hαβ)
        simp only [↓reduceIte, h2, add_zero]
        rw [plaquetteLinkIncidence_first_dir _ _ hαβ, plaquetteLinkIncidence_first_dir _ _ hαβ,
            shiftSite_unshiftSite]
        have ha : shiftSite x τ ≠ x := shiftSite_ne_self_of_two_le hL x τ
        have hb : shiftSite x τ ≠ shiftSite x β :=
          shiftSite_ne_of_apply_eq hL (by unfold shiftSite; simp [hτβ])
        have hc : shiftSite x τ ≠ unshiftSite x β :=
          shiftSite_ne_of_apply_eq hL (by unfold unshiftSite; simp [hτβ])
        simp [ha, hb, hc]
      · by_cases h2 : κ = β
        · subst h2
          have hτα : τ ≠ α := by
            intro hEq; subst hEq; exact hq rfl
          simp only [h1, ↓reduceIte, zero_add]
          rw [plaquetteLinkIncidence_second_dir _ _ hαβ, plaquetteLinkIncidence_second_dir _ _ hαβ,
              shiftSite_unshiftSite]
          have ha : shiftSite x τ ≠ x := shiftSite_ne_self_of_two_le hL x τ
          have hb : shiftSite x τ ≠ shiftSite x α :=
            shiftSite_ne_of_apply_eq hL (by unfold shiftSite; simp [hτα])
          have hc : shiftSite x τ ≠ unshiftSite x α :=
            shiftSite_ne_of_apply_eq hL (by unfold unshiftSite; simp [hτα])
          simp [ha, hb, hc]
        · simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma unshiftSite_shiftSite_comm {L : ℕ}
    (x : Site4D (fun _ => L)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    shiftSite (unshiftSite x ν) μ = unshiftSite (shiftSite x μ) ν := by
  ext α
  unfold shiftSite unshiftSite
  by_cases h1 : α = μ
  · subst h1
    simp [hμν, hμν.symm]
  · by_cases h2 : α = ν
    · subst h2
      simp [h1]
    · simp [h1, h2]

private lemma plaquette_gram_row_sq_sum {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (p₁ : Plaquette4D (fun _ => L)) :
    (∑ p₂ : Plaquette4D (fun _ => L),
      (∑ e : Link4D (fun _ => L),
        plaquetteLinkIncidence p₁ e * plaquetteLinkIncidence p₂ e) ^ 2) =
    if (2 : ZMod L) = 0 then 40 else 36 := by
  rcases p₁ with ⟨⟨x, μ, ν⟩, hμν⟩
  have hne : μ ≠ ν := ne_of_lt hμν
  have he_deg := (lattice4d_plaquette_link_incidence_degrees.2 L hL).2.1
  let eA : Link4D (fun _ => L) := (x, μ)
  let eB : Link4D (fun _ => L) := (shiftSite x μ, ν)
  let eC : Link4D (fun _ => L) := (shiftSite x ν, μ)
  let eD : Link4D (fun _ => L) := (x, ν)
  have h_inner : ∀ p₂ : Plaquette4D (fun _ => L),
      (∑ e : Link4D (fun _ => L),
        plaquetteLinkIncidence ⟨(x, μ, ν), hμν⟩ e * plaquetteLinkIncidence p₂ e) =
      plaquetteLinkIncidence p₂ eA + plaquetteLinkIncidence p₂ eB -
        plaquetteLinkIncidence p₂ eC - plaquetteLinkIncidence p₂ eD := by
    intro p₂
    rw [sum_link_plaquetteLinkIncidence_mul]
  have h_expand : ∀ p₂ : Plaquette4D (fun _ => L),
      (∑ e : Link4D (fun _ => L),
        plaquetteLinkIncidence ⟨(x, μ, ν), hμν⟩ e * plaquetteLinkIncidence p₂ e) ^ 2 =
      ((plaquetteLinkIncidence p₂ eA) ^ 2 + (plaquetteLinkIncidence p₂ eB) ^ 2 +
       (plaquetteLinkIncidence p₂ eC) ^ 2 + (plaquetteLinkIncidence p₂ eD) ^ 2) +
      2 * (plaquetteLinkIncidence p₂ eA * plaquetteLinkIncidence p₂ eB -
           plaquetteLinkIncidence p₂ eA * plaquetteLinkIncidence p₂ eC -
           plaquetteLinkIncidence p₂ eA * plaquetteLinkIncidence p₂ eD -
           plaquetteLinkIncidence p₂ eC * plaquetteLinkIncidence p₂ eB -
           plaquetteLinkIncidence p₂ eD * plaquetteLinkIncidence p₂ eB +
           plaquetteLinkIncidence p₂ eC * plaquetteLinkIncidence p₂ eD) := by
    intro p₂
    rw [h_inner p₂]
    ring
  have hAB : (∑ p₂ : Plaquette4D (fun _ => L),
      plaquetteLinkIncidence p₂ eA * plaquetteLinkIncidence p₂ eB) = 1 := by
    dsimp [eA, eB]
    rw [sum_plaquette_incidence_mul_of_lt x (shiftSite x μ) hμν,
        plaquetteLinkIncidence_second_dir _ _ hμν, plaquetteLinkIncidence_second_dir _ _ hμν]
    have h1 : shiftSite x μ ≠ x := shiftSite_ne_self_of_two_le hL x μ
    have h2 : shiftSite x μ ≠ shiftSite (unshiftSite x ν) μ := by
      rw [unshiftSite_shiftSite_comm x hne]
      exact (unshiftSite_ne_self_of_two_le hL (shiftSite x μ) ν).symm
    have h3 : shiftSite x μ ≠ unshiftSite x ν :=
      (unshiftSite_ne_of_apply_eq hL (by unfold shiftSite; simp [hne.symm])).symm
    simp [h1, h2, h3]
  have hAD : (∑ p₂ : Plaquette4D (fun _ => L),
      plaquetteLinkIncidence p₂ eA * plaquetteLinkIncidence p₂ eD) = -1 := by
    dsimp [eA, eD]
    rw [sum_plaquette_incidence_mul_of_lt x x hμν,
        plaquetteLinkIncidence_second_dir _ _ hμν, plaquetteLinkIncidence_second_dir _ _ hμν]
    have h1 : x ≠ shiftSite x μ := (shiftSite_ne_self_of_two_le hL x μ).symm
    have h2 : x ≠ shiftSite (unshiftSite x ν) μ := by
      rw [unshiftSite_shiftSite_comm x hne]
      exact (unshiftSite_ne_of_apply_eq hL (by unfold shiftSite; simp [hne.symm])).symm
    have h3 : x ≠ unshiftSite x ν := (unshiftSite_ne_self_of_two_le hL x ν).symm
    simp [h1, h2, h3]
  have hCB : (∑ p₂ : Plaquette4D (fun _ => L),
      plaquetteLinkIncidence p₂ eC * plaquetteLinkIncidence p₂ eB) = -1 := by
    dsimp [eC, eB]
    rw [sum_plaquette_incidence_mul_of_lt (shiftSite x ν) (shiftSite x μ) hμν,
        unshiftSite_shiftSite,
        plaquetteLinkIncidence_second_dir _ _ hμν, plaquetteLinkIncidence_second_dir _ _ hμν]
    have h1 : shiftSite x μ ≠ x := shiftSite_ne_self_of_two_le hL x μ
    have h2 : shiftSite x μ ≠ shiftSite (shiftSite x ν) μ := by
      rw [shiftSite_comm x ν μ]
      exact (shiftSite_ne_self_of_two_le hL (shiftSite x μ) ν).symm
    have h3 : shiftSite x μ ≠ shiftSite x ν :=
      (shiftSite_ne_of_apply_eq hL (by unfold shiftSite; simp [hne.symm])).symm
    simp [h1, h2, h3]
  have hCD : (∑ p₂ : Plaquette4D (fun _ => L),
      plaquetteLinkIncidence p₂ eC * plaquetteLinkIncidence p₂ eD) = 1 := by
    dsimp [eC, eD]
    rw [sum_plaquette_incidence_mul_of_lt (shiftSite x ν) x hμν,
        unshiftSite_shiftSite,
        plaquetteLinkIncidence_second_dir _ _ hμν, plaquetteLinkIncidence_second_dir _ _ hμν]
    have h1 : x ≠ shiftSite x μ := (shiftSite_ne_self_of_two_le hL x μ).symm
    have h2 : x ≠ shiftSite (shiftSite x ν) μ := by
      rw [shiftSite_comm x ν μ]
      exact (shiftSite_ne_of_apply_eq hL (by unfold shiftSite; simp [hne.symm])).symm
    have h3 : x ≠ shiftSite x ν := (shiftSite_ne_self_of_two_le hL x ν).symm
    simp [h1, h2, h3]
  have hAC : (∑ p₂ : Plaquette4D (fun _ => L),
      plaquetteLinkIncidence p₂ eA * plaquetteLinkIncidence p₂ eC) =
      if (2 : ZMod L) = 0 then -2 else -1 :=
    sum_plaquette_incidence_mul_shift_perp hL x hne
  have hDB : (∑ p₂ : Plaquette4D (fun _ => L),
      plaquetteLinkIncidence p₂ eD * plaquetteLinkIncidence p₂ eB) =
      if (2 : ZMod L) = 0 then -2 else -1 :=
    sum_plaquette_incidence_mul_shift_perp hL x hne.symm
  simp_rw [h_expand]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [he_deg eA, he_deg eB, he_deg eC, he_deg eD]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [hAB, hAC, hAD, hCB, hDB, hCD]
  split_ifs <;> norm_num

/-- **Theorem 11 (Exact 4D `Lattice4DWilson` Curl Squared-Gram Trace Dichotomy:
`240 · 2⁴ = 3840` at `L = 2` vs. Universal `216 L⁴` for All `L ≥ 3`)**:
Directly on `Lattice4DWilson` (`Plaquette4D`, `Link4D`, `plaquetteLinkIncidence`):
1. For every `L : ℕ`, `Tr((d₁ d₁ᵀ)²) = Tr((d₁ᵀ d₁)²)` (`∑_{p₁,p₂} (∑_e d₁(p₁,e) d₁(p₂,e))² =
   ∑_{e₁,e₂} (∑_p d₁(p,e₁) d₁(p,e₂))²`);
2. For every `L ≥ 2` and every plaquette `p₁`, the row squared-overlap sum equals `40` when
   `(2 : ZMod L) = 0` (`L = 2`, periodic wrap-around `x + e_τ = x - e_τ`) and `36` otherwise;
3. Consequently, the total squared-Gram trace equals `240 · 2⁴ = 3840` at `L = 2`, and equals
   `216 L⁴` universally for all `L ≥ 3`. -/
public theorem lattice4d_curl_squared_gram_trace_dichotomy_216_vs_240 :
    (∀ (L : ℕ) [NeZero L],
      (∑ p₁ : Plaquette4D (fun _ => L), ∑ p₂ : Plaquette4D (fun _ => L),
        (∑ e : Link4D (fun _ => L),
          plaquetteLinkIncidence p₁ e * plaquetteLinkIncidence p₂ e) ^ 2) =
      (∑ e₁ : Link4D (fun _ => L), ∑ e₂ : Link4D (fun _ => L),
        (∑ p : Plaquette4D (fun _ => L),
          plaquetteLinkIncidence p e₁ * plaquetteLinkIncidence p e₂) ^ 2)) ∧
    (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∀ p₁ : Plaquette4D (fun _ => L),
        (∑ p₂ : Plaquette4D (fun _ => L),
          (∑ e : Link4D (fun _ => L),
            plaquetteLinkIncidence p₁ e * plaquetteLinkIncidence p₂ e) ^ 2) =
        if (2 : ZMod L) = 0 then 40 else 36) ∧
    ((∑ p₁ : Plaquette4D (fun _ => 2), ∑ p₂ : Plaquette4D (fun _ => 2),
        (∑ e : Link4D (fun _ => 2),
          plaquetteLinkIncidence p₁ e * plaquetteLinkIncidence p₂ e) ^ 2) =
      240 * (2 : ℤ) ^ 4) ∧
    (∀ (L : ℕ) [NeZero L], 3 ≤ L →
      (∑ p₁ : Plaquette4D (fun _ => L), ∑ p₂ : Plaquette4D (fun _ => L),
        (∑ e : Link4D (fun _ => L),
          plaquetteLinkIncidence p₁ e * plaquetteLinkIncidence p₂ e) ^ 2) =
      216 * (L : ℤ) ^ 4) := by
  refine ⟨fun L _ => sum_sq_gram_comm (plaquetteLinkIncidence (L := L)),
          fun L _ hL p₁ => plaquette_gram_row_sq_sum hL p₁, ?_, ?_⟩
  · have h2 : (2 : ZMod 2) = 0 := by decide
    have hrow : ∀ p₁ : Plaquette4D (fun _ => 2),
        (∑ p₂ : Plaquette4D (fun _ => 2),
          (∑ e : Link4D (fun _ => 2),
            plaquetteLinkIncidence p₁ e * plaquetteLinkIncidence p₂ e) ^ 2) = 40 := by
      intro p₁
      rw [plaquette_gram_row_sq_sum (by decide : 2 ≤ 2) p₁, ite_eq_left h2]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, card_plaquette4d 2]
    norm_num
  · intro L _ hL
    have h2 : (2 : ZMod L) ≠ 0 := zmod_two_ne_zero_of_three_le hL
    have hrow : ∀ p₁ : Plaquette4D (fun _ => L),
        (∑ p₂ : Plaquette4D (fun _ => L),
          (∑ e : Link4D (fun _ => L),
            plaquetteLinkIncidence p₁ e * plaquetteLinkIncidence p₂ e) ^ 2) = 36 := by
      intro p₁
      rw [plaquette_gram_row_sq_sum (by omega : 2 ≤ L) p₁, ite_eq_right h2]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, card_plaquette4d L]
    ring

private lemma expect_centered_sq_eq {Ω : Type*} (E : (Ω → ℝ) → ℝ)
    (hE_one : E (fun _ => 1) = 1)
    (hE_add : ∀ f g : Ω → ℝ, E (fun ω => f ω + g ω) = E f + E g)
    (hE_smul : ∀ (c : ℝ) (f : Ω → ℝ), E (fun ω => c * f ω) = c * E f)
    (f : Ω → ℝ) :
    E (fun ω => (f ω - E f) ^ 2) = E (fun ω => (f ω) ^ 2) - (E f) ^ 2 := by
  have hpt : (fun ω => (f ω - E f) ^ 2) =
      (fun ω => ((f ω) ^ 2 + (-2 * E f) * f ω) + ((E f) ^ 2) * (1 : ℝ)) := by
    ext ω; ring
  rw [hpt, hE_add, hE_add, hE_smul, hE_smul, hE_one]
  ring

private lemma expect_mono_of_nonneg {Ω : Type*} (E : (Ω → ℝ) → ℝ)
    (hE_add : ∀ f g : Ω → ℝ, E (fun ω => f ω + g ω) = E f + E g)
    (hE_smul : ∀ (c : ℝ) (f : Ω → ℝ), E (fun ω => c * f ω) = c * E f)
    (hE_nonneg : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ E f)
    {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    E f ≤ E g := by
  have hdiff : 0 ≤ E (fun ω => g ω + (-1 : ℝ) * f ω) :=
    hE_nonneg _ (fun ω => by linarith [hfg ω])
  rw [hE_add, hE_smul] at hdiff
  linarith

/-- **Theorem 12 (Non-Perturbative All-Coupling Bochner–Witten Specific-Heat Identity &
Bimodal Phase-Coexistence Score-Variance Locking)**:
For any positive normalized linear expectation functional `E` (`E 1 = 1`), any Casimir `C₂ : ℝ`
and coupling `β > 0`, and observables `S` (Wilson plaquette sum), `Q` (`|∇ S|²`), and `LS` (`L_β S`)
satisfying `L_β S = -4 C₂ S + β Q`, `E[L_β S] = 0`, and integration by parts `E[S · L_β S] = -E[Q]`:
1. `E[Q] = (4 C₂ / β) E[S]` and
   `16 C₂² Var_E(S) = (32 C₂² / β) E[S] + β² Var_E(Q) - E[(L_β S)²]`
   (hence `16 C₂² Var_E(S) ≤ (32 C₂² / β) E[S] + β² Var_E(Q)`);
2. For any bimodal indicators `I₁, I₂ ≥ 0` (`I₁ + I₂ ≤ 1`) supported on `{S ≤ P_vol u₁}` and
   `{S ≥ P_vol u₂}` (`u₁ ≤ u₂`, `P_vol > 0`) with `E[I₁] ≥ p > 0` and `E[I₂] ≥ q > 0`,
   `((p q) / (p + q)) P_vol² (u₂ - u₁)² ≤ Var_E(S)`;
3. Whenever `E[S] ≤ P_vol` and `P_vol² Δu² / 4 ≤ Var_E(S)` (`P_vol > 0`, `Δu ≥ 0`), the intensive
   score variance is locked from below by
   `(4 C₂² / β²) Δu² - 32 C₂² / (β³ P_vol) ≤ Var_E(Q) / P_vol²`. -/
public theorem bochner_witten_specific_heat_and_coexistence_score_variance_locking
    {Ω : Type*} :
    (∀ (E : (Ω → ℝ) → ℝ),
      E (fun _ => 1) = 1 →
      (∀ f g : Ω → ℝ, E (fun ω => f ω + g ω) = E f + E g) →
      (∀ (c : ℝ) (f : Ω → ℝ), E (fun ω => c * f ω) = c * E f) →
      (∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ E f) →
      ∀ (C₂ β : ℝ) (S Q LS : Ω → ℝ),
        0 < β →
        (∀ ω, LS ω = -4 * C₂ * S ω + β * Q ω) →
        E LS = 0 →
        E (fun ω => S ω * LS ω) = -E Q →
        E Q = (4 * C₂ / β) * E S ∧
        16 * C₂ ^ 2 * E (fun ω => (S ω - E S) ^ 2) =
          (32 * C₂ ^ 2 / β) * E S + β ^ 2 * E (fun ω => (Q ω - E Q) ^ 2) -
            E (fun ω => (LS ω) ^ 2) ∧
        16 * C₂ ^ 2 * E (fun ω => (S ω - E S) ^ 2) ≤
          (32 * C₂ ^ 2 / β) * E S + β ^ 2 * E (fun ω => (Q ω - E Q) ^ 2)) ∧
    (∀ (E : (Ω → ℝ) → ℝ),
      (∀ f g : Ω → ℝ, E (fun ω => f ω + g ω) = E f + E g) →
      (∀ (c : ℝ) (f : Ω → ℝ), E (fun ω => c * f ω) = c * E f) →
      (∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ E f) →
      ∀ (S I₁ I₂ : Ω → ℝ) (P_vol u₁ u₂ p q : ℝ),
        0 < P_vol → u₁ ≤ u₂ → 0 < p → 0 < q →
        (∀ ω, 0 ≤ I₁ ω) → (∀ ω, 0 ≤ I₂ ω) → (∀ ω, I₁ ω + I₂ ω ≤ 1) →
        (∀ ω, I₁ ω ≠ 0 → S ω ≤ P_vol * u₁) →
        (∀ ω, I₂ ω ≠ 0 → P_vol * u₂ ≤ S ω) →
        p ≤ E I₁ → q ≤ E I₂ →
        ((p * q) / (p + q)) * P_vol ^ 2 * (u₂ - u₁) ^ 2 ≤
          E (fun ω => (S ω - E S) ^ 2)) ∧
    (∀ (E : (Ω → ℝ) → ℝ),
      E (fun _ => 1) = 1 →
      (∀ f g : Ω → ℝ, E (fun ω => f ω + g ω) = E f + E g) →
      (∀ (c : ℝ) (f : Ω → ℝ), E (fun ω => c * f ω) = c * E f) →
      (∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ E f) →
      ∀ (C₂ β P_vol Δu : ℝ) (S Q LS : Ω → ℝ),
        0 < β → 0 < P_vol → 0 ≤ Δu →
        (∀ ω, LS ω = -4 * C₂ * S ω + β * Q ω) →
        E LS = 0 →
        E (fun ω => S ω * LS ω) = -E Q →
        E S ≤ P_vol →
        P_vol ^ 2 * Δu ^ 2 / 4 ≤ E (fun ω => (S ω - E S) ^ 2) →
        (4 * C₂ ^ 2 / β ^ 2) * Δu ^ 2 - 32 * C₂ ^ 2 / (β ^ 3 * P_vol) ≤
          E (fun ω => (Q ω - E Q) ^ 2) / P_vol ^ 2) := by
  have h_bw : ∀ (E : (Ω → ℝ) → ℝ),
      E (fun _ => 1) = 1 →
      (∀ f g : Ω → ℝ, E (fun ω => f ω + g ω) = E f + E g) →
      (∀ (c : ℝ) (f : Ω → ℝ), E (fun ω => c * f ω) = c * E f) →
      (∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ E f) →
      ∀ (C₂ β : ℝ) (S Q LS : Ω → ℝ),
        0 < β →
        (∀ ω, LS ω = -4 * C₂ * S ω + β * Q ω) →
        E LS = 0 →
        E (fun ω => S ω * LS ω) = -E Q →
        E Q = (4 * C₂ / β) * E S ∧
        16 * C₂ ^ 2 * E (fun ω => (S ω - E S) ^ 2) =
          (32 * C₂ ^ 2 / β) * E S + β ^ 2 * E (fun ω => (Q ω - E Q) ^ 2) -
            E (fun ω => (LS ω) ^ 2) ∧
        16 * C₂ ^ 2 * E (fun ω => (S ω - E S) ^ 2) ≤
          (32 * C₂ ^ 2 / β) * E S + β ^ 2 * E (fun ω => (Q ω - E Q) ^ 2) := by
    intro E hE_one hE_add hE_smul hE_nonneg C₂ β S Q LS hβ hLS hE_LS hIBP
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have h1_fun : LS = (fun ω => (-4 * C₂) * S ω + β * Q ω) := by
      ext ω; exact hLS ω
    have h1 : β * E Q = 4 * C₂ * E S := by
      have h := hE_LS
      rw [h1_fun, hE_add, hE_smul, hE_smul] at h
      linarith
    have hEQ : E Q = (4 * C₂ / β) * E S := by
      apply mul_left_cancel₀ hβ_ne
      rw [h1]
      field_simp [hβ_ne]
    have h2_fun : (fun ω => S ω * LS ω) =
        (fun ω => (-4 * C₂) * (S ω) ^ 2 + β * (S ω * Q ω)) := by
      ext ω; rw [hLS ω]; ring
    have h2 : β * E (fun ω => S ω * Q ω) = 4 * C₂ * E (fun ω => (S ω) ^ 2) - E Q := by
      have h := hIBP
      rw [h2_fun, hE_add, hE_smul, hE_smul] at h
      linarith
    have h3_fun : (fun ω => (LS ω) ^ 2) =
        (fun ω => ((16 * C₂ ^ 2) * (S ω) ^ 2 + (-8 * C₂ * β) * (S ω * Q ω)) +
          (β ^ 2) * (Q ω) ^ 2) := by
      ext ω; rw [hLS ω]; ring
    have h3 : E (fun ω => (LS ω) ^ 2) =
        16 * C₂ ^ 2 * E (fun ω => (S ω) ^ 2) - 8 * C₂ * (β * E (fun ω => S ω * Q ω)) +
          β ^ 2 * E (fun ω => (Q ω) ^ 2) := by
      rw [h3_fun, hE_add, hE_add, hE_smul, hE_smul, hE_smul]
      ring
    rw [h2] at h3
    have h_varS := expect_centered_sq_eq E hE_one hE_add hE_smul S
    have h_varQ := expect_centered_sq_eq E hE_one hE_add hE_smul Q
    have h_sq_rel : β ^ 2 * (E Q) ^ 2 = 16 * C₂ ^ 2 * (E S) ^ 2 := by
      calc β ^ 2 * (E Q) ^ 2 = (β * E Q) ^ 2 := by ring
        _ = (4 * C₂ * E S) ^ 2 := by rw [h1]
        _ = 16 * C₂ ^ 2 * (E S) ^ 2 := by ring
    have h_ident : 16 * C₂ ^ 2 * E (fun ω => (S ω - E S) ^ 2) =
        (32 * C₂ ^ 2 / β) * E S + β ^ 2 * E (fun ω => (Q ω - E Q) ^ 2) -
          E (fun ω => (LS ω) ^ 2) := by
      rw [h_varS, h_varQ, h3]
      apply mul_left_cancel₀ hβ_ne
      calc
        β * (16 * C₂ ^ 2 * (E (fun ω => (S ω) ^ 2) - (E S) ^ 2))
            = 16 * C₂ ^ 2 * β * E (fun ω => (S ω) ^ 2) -
                β * (16 * C₂ ^ 2 * (E S) ^ 2) := by ring
        _ = 16 * C₂ ^ 2 * β * E (fun ω => (S ω) ^ 2) -
              β * (β ^ 2 * (E Q) ^ 2) := by rw [← h_sq_rel]
        _ = 8 * C₂ * (β * E Q) +
              (β * ((32 * C₂ ^ 2 / β) * E S +
                β ^ 2 * (E (fun ω => (Q ω) ^ 2) - (E Q) ^ 2) -
                (16 * C₂ ^ 2 * E (fun ω => (S ω) ^ 2) -
                  8 * C₂ * (4 * C₂ * E (fun ω => (S ω) ^ 2) - E Q) +
                  β ^ 2 * E (fun ω => (Q ω) ^ 2))) -
               32 * C₂ ^ 2 * E S) := by
              field_simp [hβ_ne]
              ring
        _ = β * ((32 * C₂ ^ 2 / β) * E S +
              β ^ 2 * (E (fun ω => (Q ω) ^ 2) - (E Q) ^ 2) -
              (16 * C₂ ^ 2 * E (fun ω => (S ω) ^ 2) -
                8 * C₂ * (4 * C₂ * E (fun ω => (S ω) ^ 2) - E Q) +
                β ^ 2 * E (fun ω => (Q ω) ^ 2))) := by
              rw [h1]
              ring
    have hLS2_nn : 0 ≤ E (fun ω => (LS ω) ^ 2) :=
      hE_nonneg _ (fun ω => sq_nonneg (LS ω))
    exact ⟨hEQ, h_ident, by linarith⟩
  refine ⟨h_bw, ?_, ?_⟩
  · intro E hE_add hE_smul hE_nonneg S I₁ I₂ P_vol u₁ u₂ p q
      hP hu hp hq hI₁_nn hI₂_nn hI_sum hS₁ hS₂ hpE hqE
    let a := P_vol * u₁
    let b := P_vol * u₂
    let m := E S
    have hab : a ≤ b := mul_le_mul_of_nonneg_left hu (le_of_lt hP)
    have h_ba : b - a = P_vol * (u₂ - u₁) := by dsimp [a, b]; ring
    have h_rewrite : ((p * q) / (p + q)) * P_vol ^ 2 * (u₂ - u₁) ^ 2 =
        ((p * q) / (p + q)) * (b - a) ^ 2 := by
      rw [h_ba]; ring
    rw [h_rewrite]
    by_cases hab_eq : a = b
    · rw [hab_eq, sub_self]
      have h0 : ((p * q) / (p + q)) * (0 : ℝ) ^ 2 = 0 := by ring
      rw [h0]
      exact hE_nonneg _ (fun ω => sq_nonneg _)
    · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
      by_cases hma : m ≤ a
      · have hpt : ∀ ω, ((b - a) ^ 2) * I₂ ω ≤ (S ω - m) ^ 2 := by
          intro ω
          by_cases h0 : I₂ ω = 0
          · rw [h0, mul_zero]; exact sq_nonneg _
          · have hSω : b ≤ S ω := hS₂ ω h0
            have hI₂_le : I₂ ω ≤ 1 := by linarith [hI₁_nn ω, hI_sum ω]
            have hsq : (b - a) ^ 2 ≤ (S ω - m) ^ 2 := by nlinarith
            calc ((b - a) ^ 2) * I₂ ω ≤ ((b - a) ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left hI₂_le (sq_nonneg _)
              _ ≤ (S ω - m) ^ 2 := by linarith
        have hE_le := expect_mono_of_nonneg E hE_add hE_smul hE_nonneg hpt
        rw [hE_smul] at hE_le
        have hq_le : ((p * q) / (p + q)) ≤ q := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        calc ((p * q) / (p + q)) * (b - a) ^ 2
            ≤ q * (b - a) ^ 2 := mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)
          _ ≤ (b - a) ^ 2 * E I₂ := by nlinarith [sq_nonneg (b - a)]
          _ ≤ E (fun ω => (S ω - m) ^ 2) := hE_le
      · push Not at hma
        by_cases hmb : b ≤ m
        · have hpt : ∀ ω, ((b - a) ^ 2) * I₁ ω ≤ (S ω - m) ^ 2 := by
            intro ω
            by_cases h0 : I₁ ω = 0
            · rw [h0, mul_zero]; exact sq_nonneg _
            · have hSω : S ω ≤ a := hS₁ ω h0
              have hI₁_le : I₁ ω ≤ 1 := by linarith [hI₂_nn ω, hI_sum ω]
              have hsq : (b - a) ^ 2 ≤ (S ω - m) ^ 2 := by nlinarith
              calc ((b - a) ^ 2) * I₁ ω ≤ ((b - a) ^ 2) * 1 :=
                  mul_le_mul_of_nonneg_left hI₁_le (sq_nonneg _)
                _ ≤ (S ω - m) ^ 2 := by linarith
          have hE_le := expect_mono_of_nonneg E hE_add hE_smul hE_nonneg hpt
          rw [hE_smul] at hE_le
          have hp_le : ((p * q) / (p + q)) ≤ p := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          calc ((p * q) / (p + q)) * (b - a) ^ 2
              ≤ p * (b - a) ^ 2 := mul_le_mul_of_nonneg_right hp_le (sq_nonneg _)
            _ ≤ (b - a) ^ 2 * E I₁ := by nlinarith [sq_nonneg (b - a)]
            _ ≤ E (fun ω => (S ω - m) ^ 2) := hE_le
        · push Not at hmb
          have hpt : ∀ ω,
              ((m - a) ^ 2) * I₁ ω + ((b - m) ^ 2) * I₂ ω ≤ (S ω - m) ^ 2 := by
            intro ω
            by_cases h1 : I₁ ω = 0
            · rw [h1, mul_zero, zero_add]
              by_cases h2 : I₂ ω = 0
              · rw [h2, mul_zero]; exact sq_nonneg _
              · have hSω : b ≤ S ω := hS₂ ω h2
                have hI₂_le : I₂ ω ≤ 1 := by linarith [hI₁_nn ω, hI_sum ω]
                have hsq : (b - m) ^ 2 ≤ (S ω - m) ^ 2 := by nlinarith
                calc ((b - m) ^ 2) * I₂ ω ≤ ((b - m) ^ 2) * 1 :=
                    mul_le_mul_of_nonneg_left hI₂_le (sq_nonneg _)
                  _ ≤ (S ω - m) ^ 2 := by linarith
            · have hSω1 : S ω ≤ a := hS₁ ω h1
              have h2 : I₂ ω = 0 := by
                by_contra h2_ne
                have hSω2 : b ≤ S ω := hS₂ ω h2_ne
                linarith
              rw [h2, mul_zero, add_zero]
              have hI₁_le : I₁ ω ≤ 1 := by linarith [hI₂_nn ω, hI_sum ω]
              have hsq : (m - a) ^ 2 ≤ (S ω - m) ^ 2 := by nlinarith
              calc ((m - a) ^ 2) * I₁ ω ≤ ((m - a) ^ 2) * 1 :=
                  mul_le_mul_of_nonneg_left hI₁_le (sq_nonneg _)
                _ ≤ (S ω - m) ^ 2 := by linarith
          have hE_le := expect_mono_of_nonneg E hE_add hE_smul hE_nonneg hpt
          rw [hE_add, hE_smul, hE_smul] at hE_le
          have h_cs : ((p * q) / (p + q)) * (b - a) ^ 2 ≤
              p * (m - a) ^ 2 + q * (b - m) ^ 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
            have hid : (p * (m - a) ^ 2 + q * (b - m) ^ 2) * (p + q) -
                p * q * (b - a) ^ 2 = (p * (m - a) - q * (b - m)) ^ 2 := by ring
            nlinarith [sq_nonneg (p * (m - a) - q * (b - m))]
          calc ((p * q) / (p + q)) * (b - a) ^ 2
              ≤ p * (m - a) ^ 2 + q * (b - m) ^ 2 := h_cs
            _ ≤ (m - a) ^ 2 * E I₁ + (b - m) ^ 2 * E I₂ := by
                  nlinarith [sq_nonneg (m - a), sq_nonneg (b - m)]
            _ ≤ E (fun ω => (S ω - m) ^ 2) := hE_le
  · intro E hE_one hE_add hE_smul hE_nonneg C₂ β P_vol Δu S Q LS
      hβ hP _ hLS hE_LS hIBP hES_ub hVarS_lb
    have h_ub := (h_bw E hE_one hE_add hE_smul hE_nonneg C₂ β S Q LS hβ hLS hE_LS hIBP).2.2
    have h1 : 4 * C₂ ^ 2 * P_vol ^ 2 * Δu ^ 2 ≤
        16 * C₂ ^ 2 * E (fun ω => (S ω - E S) ^ 2) := by
      nlinarith [sq_nonneg C₂]
    have h2 : (32 * C₂ ^ 2 / β) * E S ≤ (32 * C₂ ^ 2 / β) * P_vol :=
      mul_le_mul_of_nonneg_left hES_ub (div_nonneg (by positivity) (le_of_lt hβ))
    have h3 : 4 * C₂ ^ 2 * P_vol ^ 2 * Δu ^ 2 - (32 * C₂ ^ 2 / β) * P_vol ≤
        β ^ 2 * E (fun ω => (Q ω - E Q) ^ 2) := by linarith
    rw [le_div_iff₀ (by positivity : 0 < P_vol ^ 2)]
    have hdiv := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ β ^ 2)
    have hL_eq : (4 * C₂ ^ 2 * P_vol ^ 2 * Δu ^ 2 - (32 * C₂ ^ 2 / β) * P_vol) / β ^ 2 =
        ((4 * C₂ ^ 2 / β ^ 2) * Δu ^ 2 - 32 * C₂ ^ 2 / (β ^ 3 * P_vol)) * P_vol ^ 2 := by
      field_simp [ne_of_gt hβ, ne_of_gt hP]
    have hR_eq : (β ^ 2 * E (fun ω => (Q ω - E Q) ^ 2)) / β ^ 2 =
        E (fun ω => (Q ω - E Q) ^ 2) := by
      field_simp [ne_of_gt hβ]
    linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.RelativeEntropyPeierlsAndLinearCenterDoubling
