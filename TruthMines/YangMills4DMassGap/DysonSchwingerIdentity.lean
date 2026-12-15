module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.YangMills4DMassGap.PlaquetteIncidence
public import TruthMines.YangMills4DMassGap.SUNCasimir

/-!
# Exact Single-Link Second-Variation 4D `SU(N)` Dyson–Schwinger Identity

Proves from left-invariance of the product `SU(N)` Haar measure `configHaar N L` and dominated
second-order differentiation along `sunExp B hB htr t ∈ SU(N)` the exact non-perturbative
Schwinger–Dyson balance identity (`wilsonExpectation_sq_firstVar_eq_secondVar`):
for every link `e₀ : Link4D L`, traceless Hermitian `B ∈ 𝔰𝔲(N)`, and `β ∈ ℝ`,
`⟨(actionFirstVar β e₀ B)²⟩_{N, L, β} = ⟨actionSecondVar β e₀ B⟩_{N, L, β}`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 3: Parametric Differentiation on Compact Configuration Space and 2nd Variation -/

private theorem hasDerivAt_integral_compact_prob {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (F F' : ℝ → GaugeConfig N L → ℝ) (t₀ : ℝ)
    (hF_cont : ∀ t : ℝ, Continuous (F t))
    (hF'_cont : Continuous (F' t₀))
    (hF'_bdd : ∃ C : ℝ, ∀ (t : ℝ) (U : GaugeConfig N L), |F' t U| ≤ C)
    (h_deriv : ∀ (U : GaugeConfig N L) (t : ℝ), HasDerivAt (fun r => F r U) (F' t U) t) :
    HasDerivAt (fun t => ∫ U : GaugeConfig N L, F t U ∂(configHaar N L))
      (∫ U : GaugeConfig N L, F' t₀ U ∂(configHaar N L)) t₀ := by
  rcases hF'_bdd with ⟨C, hC⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (bound := fun _ => C)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    ((hF_cont t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U t _ => by rw [Real.norm_eq_abs]; exact hC t U)
    (integrable_const C)
    (Filter.Eventually.of_forall fun U t _ => h_deriv U t)).2

/-- First derivative `∂_t S_W(β, U_t)|_{t=0}` along link `e₀` and `B ∈ 𝔰𝔲(N)`. -/
noncomputable def actionFirstVar {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) (U : GaugeConfig N L) : ℝ :=
  (β / (N : ℝ)) * ∑ p ∈ incidentPlaquettes e₀,
    ((B * (rootedIncidentHolonomy U e₀ p).1).trace).im

/-- Second derivative `∂_t² S_W(β, U_t)|_{t=0}` along link `e₀` and `B ∈ 𝔰𝔲(N)`. -/
noncomputable def actionSecondVar {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) (U : GaugeConfig N L) : ℝ :=
  (β / (N : ℝ)) * ∑ p ∈ incidentPlaquettes e₀,
    (((B ^ 2) * (rootedIncidentHolonomy U e₀ p).1).trace).re

private theorem hasDerivAt_re_trace_unitaryExpCurve {N : ℕ}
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
      (∑ i : Fin N, (((TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)) i i).re)) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (TruthMines.Core.hasDerivAt_unitaryExpCurve_entry W B i i t)
  have hval : (∑ i : Fin N,
      (((TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)) i i).re)) =
      -((B * TruthMines.Core.unitaryExpCurve W B t).trace).im := by
    have h1 : (∑ i : Fin N,
        (((TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)) i i).re)) =
        ((TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)).trace).re := by
      change _ = Complex.reAddGroupHom (∑ i : Fin N,
        (TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)) i i)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h1, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  rwa [hval] at hd

private theorem hasDerivAt_im_trace_unitaryExpCurve {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s => -((B * TruthMines.Core.unitaryExpCurve W B s).trace).im)
      (-(((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace).re) t := by
  have hfn : (fun s => -((B * TruthMines.Core.unitaryExpCurve W B s).trace).im) =
      fun s => ∑ i : Fin N,
        (((TruthMines.Core.unitaryExpCurve W B s * (Complex.I • B)) i i).re) := by
    funext s
    have h1 : (∑ i : Fin N,
        (((TruthMines.Core.unitaryExpCurve W B s * (Complex.I • B)) i i).re)) =
        ((TruthMines.Core.unitaryExpCurve W B s * (Complex.I • B)).trace).re := by
      change _ = Complex.reAddGroupHom (∑ i : Fin N, _)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h1, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  rw [hfn]
  have hd : HasDerivAt
      (fun s => ∑ i : Fin N,
        (((TruthMines.Core.unitaryExpCurve W B s * (Complex.I • B)) i i).re))
      (∑ i : Fin N, (-((TruthMines.Core.unitaryExpCurve W B t * (B * B)) i i)).re) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (TruthMines.Core.hasDerivAt_unitaryExpCurve_deriv_entry W B i i t)
  have hval : (∑ i : Fin N, (-((TruthMines.Core.unitaryExpCurve W B t * (B * B)) i i)).re) =
      -(((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace).re := by
    simp_rw [Complex.neg_re, Finset.sum_neg_distrib, neg_inj]
    have h1 : (∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B t * (B * B)) i i).re) =
        ((TruthMines.Core.unitaryExpCurve W B t * (B * B)).trace).re := by
      change _ = Complex.reAddGroupHom (∑ i : Fin N, _)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h1, Matrix.trace_mul_comm, sq]
  rwa [hval] at hd

private theorem norm_matrix_trace_mul_le {N : ℕ}
    (A W : Matrix (Fin N) (Fin N) ℂ) :
    ‖(A * W).trace‖ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖W j i‖ := by
  unfold Matrix.trace Matrix.diag
  calc
    ‖∑ i : Fin N, (A * W) i i‖ ≤ ∑ i : Fin N, ‖(A * W) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖W j i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_mul_le _ _)

private theorem second_variation_exp_integral_eq_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (f f1 f2 : ℝ → GaugeConfig N L → ℝ) (Z₀ : ℝ)
    (hF_cont : ∀ t : ℝ, Continuous (fun U => Real.exp (-f t U)))
    (hf1_cont : ∀ t : ℝ, Continuous (f1 t))
    (hf2_cont : Continuous (f2 0))
    (hF_bdd : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ t U, |Real.exp (-f t U)| ≤ B0)
    (hf1_bdd : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ t U, |f1 t U| ≤ C1)
    (hf2_bdd : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ t U, |f2 t U| ≤ C2)
    (hf_deriv : ∀ U t, HasDerivAt (fun r => f r U) (f1 t U) t)
    (hf1_deriv : ∀ U t, HasDerivAt (fun r => f1 r U) (f2 t U) t)
    (hI_const : ∀ t : ℝ, ∫ U : GaugeConfig N L, Real.exp (-f t U) ∂(configHaar N L) = Z₀) :
    ∫ U : GaugeConfig N L,
      ((f1 0 U) ^ 2 - f2 0 U) * Real.exp (-f 0 U) ∂(configHaar N L) = 0 := by
  rcases hF_bdd with ⟨B0, _, hB0⟩
  rcases hf1_bdd with ⟨C1, hC1, hC1_bdd⟩
  rcases hf2_bdd with ⟨C2, hC2, hC2_bdd⟩
  let F : ℝ → GaugeConfig N L → ℝ := fun t U => Real.exp (-f t U)
  let F1 : ℝ → GaugeConfig N L → ℝ := fun t U => -f1 t U * F t U
  let F2 : ℝ → GaugeConfig N L → ℝ := fun t U => ((f1 t U) ^ 2 - f2 t U) * F t U
  have hF_deriv : ∀ U t, HasDerivAt (fun r => F r U) (F1 t U) t := by
    intro U t
    have hd := (Real.hasDerivAt_exp (-f t U)).comp t (hf_deriv U t).fun_neg
    have hval : Real.exp (-f t U) * -f1 t U = F1 t U := by dsimp only [F1, F]; ring
    rwa [hval] at hd
  have hF1_deriv : ∀ U t, HasDerivAt (fun r => F1 r U) (F2 t U) t := by
    intro U t
    have hd := (hf1_deriv U t).fun_neg.mul (hF_deriv U t)
    have hval : -f2 t U * F t U + -f1 t U * F1 t U = F2 t U := by dsimp only [F1, F2]; ring
    exact hd.congr_deriv hval
  have hF1_cont : ∀ t : ℝ, Continuous (F1 t) := fun t => (hf1_cont t).neg.mul (hF_cont t)
  have hF2_cont : Continuous (F2 0) := (((hf1_cont 0).pow 2).sub hf2_cont).mul (hF_cont 0)
  have hI1_zero : ∀ t : ℝ, ∫ U : GaugeConfig N L, F1 t U ∂(configHaar N L) = 0 := by
    intro t
    have hd1 := hasDerivAt_integral_compact_prob F F1 t hF_cont (hF1_cont t)
      ⟨C1 * B0, fun r U => by
        dsimp only [F1]
        rw [abs_mul, abs_neg]
        exact mul_le_mul (hC1_bdd r U) (hB0 r U) (abs_nonneg _) hC1⟩
      hF_deriv
    have hd0 : HasDerivAt (fun r => ∫ U : GaugeConfig N L, F r U ∂(configHaar N L)) 0 t := by
      simp_rw [show ∀ r, (∫ U, F r U ∂(configHaar N L)) = Z₀ from hI_const]
      exact hasDerivAt_const t Z₀
    exact hd1.unique hd0
  have hd2 := hasDerivAt_integral_compact_prob F1 F2 0 hF1_cont hF2_cont
    ⟨(C1 ^ 2 + C2) * B0, fun r U => by
      dsimp only [F2]
      rw [abs_mul]
      refine mul_le_mul ?_ (hB0 r U) (abs_nonneg _) (add_nonneg (sq_nonneg C1) hC2)
      calc
        |(f1 r U) ^ 2 - f2 r U| ≤ |(f1 r U) ^ 2| + |f2 r U| := abs_sub _ _
        _ = |f1 r U| ^ 2 + |f2 r U| := by rw [abs_pow]
        _ ≤ C1 ^ 2 + C2 := add_le_add
            (pow_le_pow_left₀ (abs_nonneg _) (hC1_bdd r U) 2) (hC2_bdd r U)⟩
    hF1_deriv
  have hd0 : HasDerivAt (fun r => ∫ U : GaugeConfig N L, F1 r U ∂(configHaar N L)) 0 0 := by
    simp_rw [hI1_zero]
    exact hasDerivAt_const 0 (0 : ℝ)
  exact hd2.unique hd0

private noncomputable def actionCurve {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  wilsonAction β (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U)

private noncomputable def actionCurveDeriv1 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ)
    (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  (β / (N : ℝ)) * ∑ p ∈ incidentPlaquettes e₀,
    ((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im

private noncomputable def actionCurveDeriv2 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ)
    (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  (β / (N : ℝ)) * ∑ p ∈ incidentPlaquettes e₀,
    (((B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re

private theorem hasDerivAt_actionCurve {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L) {B : Matrix (Fin N) (Fin N) ℂ}
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt (fun r => actionCurve β e₀ B hBH hBtr r U)
      (actionCurveDeriv1 β e₀ B t U) t := by
  have hf_eq : ∀ r : ℝ,
      actionCurve β e₀ B hBH hBtr r U =
        β * ((∑ p ∈ (Finset.univ \ incidentPlaquettes e₀),
          (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) +
        ∑ p ∈ incidentPlaquettes e₀,
          (1 - ((TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ p).1 B r).trace.re) / (N : ℝ))) := by
    intro r
    unfold actionCurve wilsonAction
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ (incidentPlaquettes e₀))]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_sdiff, incidentPlaquettes, Finset.mem_filter] at hp
      have hnot : e₀ ∉ boundaryFinset p := fun hm => hp.2 ⟨Finset.mem_univ p, hm⟩
      rw [re_trace_plaquette_singleLinkMultiplier hL U e₀ _ p]
      simp only [hnot, ↓reduceIte]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [incidentPlaquettes, Finset.mem_filter] at hp
      rw [re_trace_plaquette_singleLinkMultiplier hL U e₀ _ p]
      simp only [hp.2, ↓reduceIte]
      rfl
  rw [funext hf_eq]
  have hsum : HasDerivAt
      (fun r => ∑ p ∈ incidentPlaquettes e₀,
        (1 - ((TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ p).1 B r).trace.re) / (N : ℝ)))
      (∑ p ∈ incidentPlaquettes e₀,
        (((B * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ p).1 B t).trace).im / (N : ℝ))) t := by
    refine HasDerivAt.fun_sum fun p _ => ?_
    have hd := (hasDerivAt_re_trace_unitaryExpCurve
      (rootedIncidentHolonomy U e₀ p).1 B t).div_const (N : ℝ)
    have hc := hd.const_sub (1 : ℝ)
    have hvalc : -(-((B * TruthMines.Core.unitaryExpCurve
        (rootedIncidentHolonomy U e₀ p).1 B t).trace).im / (N : ℝ)) =
        ((B * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ p).1 B t).trace).im / (N : ℝ) := by ring
    rwa [hvalc] at hc
  have htot := (hsum.const_add
    (∑ p ∈ (Finset.univ \ incidentPlaquettes e₀),
      (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))).const_mul β
  have hval : β * (∑ p ∈ incidentPlaquettes e₀,
      (((B * TruthMines.Core.unitaryExpCurve
        (rootedIncidentHolonomy U e₀ p).1 B t).trace).im / (N : ℝ))) =
      actionCurveDeriv1 β e₀ B t U := by
    unfold actionCurveDeriv1
    rw [← Finset.sum_div, mul_div_left_comm]
    ring
  rwa [hval] at htot

private theorem hasDerivAt_actionCurveDeriv1 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt (fun r => actionCurveDeriv1 β e₀ B r U)
      (actionCurveDeriv2 β e₀ B t U) t := by
  unfold actionCurveDeriv1 actionCurveDeriv2
  have hsum : HasDerivAt
      (fun r => ∑ p ∈ incidentPlaquettes e₀,
        ((B * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ p).1 B r).trace).im)
      (∑ p ∈ incidentPlaquettes e₀,
        (((B ^ 2) * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ p).1 B t).trace).re) t := by
    refine HasDerivAt.fun_sum fun p _ => ?_
    have hd := (hasDerivAt_im_trace_unitaryExpCurve
      (rootedIncidentHolonomy U e₀ p).1 B t).fun_neg
    have hfn : (fun r => - -((B * TruthMines.Core.unitaryExpCurve
        (rootedIncidentHolonomy U e₀ p).1 B r).trace).im) =
        fun r => ((B * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ p).1 B r).trace).im := by
      funext r; ring
    rwa [hfn, neg_neg] at hd
  exact hsum.const_mul (β / (N : ℝ))

/-- **Exact Single-Link Second-Variation Dyson–Schwinger Identity**:
At every inverse coupling `β ∈ ℝ`, link `e₀`, and traceless Hermitian `B ∈ 𝔰𝔲(N)`,
`⟨(∂_t S_W)²⟩_{N, L, β} = ⟨∂_t² S_W⟩_{N, L, β}`. -/
theorem wilsonExpectation_sq_firstVar_eq_secondVar {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    (β : ℝ) (e₀ : Link4D L) {B : Matrix (Fin N) (Fin N) ℂ}
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) :
    wilsonExpectation N L β (fun U => (actionFirstVar β e₀ B U) ^ 2) =
      wilsonExpectation N L β (fun U => actionSecondVar β e₀ B U) := by
  have hF_bdd : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ (t : ℝ) (U : GaugeConfig N L),
      |Real.exp (-actionCurve β e₀ B hBH hBtr t U)| ≤ M0 := by
    refine ⟨Real.exp (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))),
      le_of_lt (Real.exp_pos _), fun t U => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    let Ut := singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U
    calc
      -actionCurve β e₀ B hBH hBtr t U ≤ |actionCurve β e₀ B hBH hBtr t U| := neg_le_abs _
      _ = |β| * |∑ p : Plaquette4D L,
            (1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))| := by
            unfold actionCurve wilsonAction; exact abs_mul _ _
      _ ≤ |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
            calc
              |∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))|
                  ≤ ∑ p : Plaquette4D L,
                      |1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    by_cases hN0 : N = 0
                    · subst hN0; norm_num
                    · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                      have habs : |((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ)| ≤ 1 := by
                        rw [abs_div, abs_of_pos hNr, div_le_one hNr]
                        exact abs_re_trace_le_dim_of_mem_unitaryGroup
                          ((Matrix.mem_specialUnitaryGroup_iff.mp
                            (plaquetteHolonomy Ut p).2).1)
                      have htri := abs_sub (1 : ℝ)
                        (((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))
                      norm_num at htri
                      linarith
              _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by simp [mul_comm (2 : ℝ)]
  have hf1_bdd : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (t : ℝ) (U : GaugeConfig N L),
      |actionCurveDeriv1 β e₀ B t U| ≤ C1 := by
    let CB : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖
    have hCB : 0 ≤ CB := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨(|β| / (N : ℝ)) * (6 * CB),
      mul_nonneg (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N)) (mul_nonneg (by norm_num) hCB),
      fun t U => ?_⟩
    unfold actionCurveDeriv1
    have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [abs_mul, abs_div, hNabs]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          ((B * TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ p).1 B t).trace).im|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |((B * TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ p).1 B t).trace).im| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, CB := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hW_unit : TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ p).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
              TruthMines.Core.unitaryExpCurve_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (rootedIncidentHolonomy U e₀ p).2).1) hBH t
            refine (Complex.abs_im_le_norm _).trans ((norm_matrix_trace_mul_le _ _).trans ?_)
            dsimp only [CB]
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW_unit j i)
      _ ≤ 6 * CB := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_incidentPlaquettes_le_six e₀) hCB
  have hf2_bdd : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ (t : ℝ) (U : GaugeConfig N L),
      |actionCurveDeriv2 β e₀ B t U| ≤ C2 := by
    let CB2 : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖(B ^ 2) i j‖
    have hCB2 : 0 ≤ CB2 := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨(|β| / (N : ℝ)) * (6 * CB2),
      mul_nonneg (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N)) (mul_nonneg (by norm_num) hCB2),
      fun t U => ?_⟩
    unfold actionCurveDeriv2
    have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [abs_mul, abs_div, hNabs]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          (((B ^ 2) * TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ p).1 B t).trace).re|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |(((B ^ 2) * TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ p).1 B t).trace).re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, CB2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hW_unit : TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ p).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
              TruthMines.Core.unitaryExpCurve_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (rootedIncidentHolonomy U e₀ p).2).1) hBH t
            refine (Complex.abs_re_le_norm _).trans ((norm_matrix_trace_mul_le _ _).trans ?_)
            dsimp only [CB2]
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW_unit j i)
      _ ≤ 6 * CB2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_incidentPlaquettes_le_six e₀) hCB2
  have hF_cont : ∀ t : ℝ,
      Continuous (fun U : GaugeConfig N L => Real.exp (-actionCurve β e₀ B hBH hBtr t U)) :=
    fun t => (continuous_boltzmannWeight β).comp (continuous_const.mul continuous_id)
  have hf1_cont : ∀ t : ℝ, Continuous (actionCurveDeriv1 β e₀ B t) := by
    intro t
    unfold actionCurveDeriv1
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hcurve_cont : Continuous (fun U : GaugeConfig N L =>
        B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_im.comp (continuous_finsetSum _ fun i _ => ?_)
    have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
      exact (continuous_apply i).comp (continuous_apply i)
    exact hentry.comp hcurve_cont
  have hf2_cont : Continuous (actionCurveDeriv2 β e₀ B 0) := by
    unfold actionCurveDeriv2
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hcurve_cont : Continuous (fun U : GaugeConfig N L =>
        (B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B 0) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
    have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
      exact (continuous_apply i).comp (continuous_apply i)
    exact hentry.comp hcurve_cont
  have hI_const : ∀ t : ℝ,
      ∫ U : GaugeConfig N L, Real.exp (-actionCurve β e₀ B hBH hBtr t U) ∂(configHaar N L) =
        partitionFunction N L β := fun t =>
    integral_mul_left_eq_self (μ := configHaar N L)
      (fun U : GaugeConfig N L => boltzmannWeight β U)
      (singleLinkMultiplier e₀ (sunExp B hBH hBtr t))
  have hI2_zero : ∫ U : GaugeConfig N L,
      ((actionCurveDeriv1 β e₀ B 0 U) ^ 2 - actionCurveDeriv2 β e₀ B 0 U) *
        Real.exp (-actionCurve β e₀ B hBH hBtr 0 U) ∂(configHaar N L) = 0 :=
    second_variation_exp_integral_eq_zero
      (actionCurve β e₀ B hBH hBtr) (actionCurveDeriv1 β e₀ B) (actionCurveDeriv2 β e₀ B)
      (partitionFunction N L β) hF_cont hf1_cont hf2_cont hF_bdd hf1_bdd hf2_bdd
      (hasDerivAt_actionCurve hL β e₀ hBH hBtr) (hasDerivAt_actionCurveDeriv1 β e₀ B) hI_const
  have hF0 : ∀ U : GaugeConfig N L,
      Real.exp (-actionCurve β e₀ B hBH hBtr 0 U) = boltzmannWeight β U := by
    intro U
    unfold actionCurve
    have hsun0 : sunExp B hBH hBtr 0 = 1 :=
      Subtype.ext (TruthMines.Core.unitaryExp_zero B)
    have h1 : singleLinkMultiplier e₀ (sunExp B hBH hBtr 0) = 1 := by
      rw [hsun0]
      funext e
      unfold singleLinkMultiplier
      split_ifs <;> rfl
    rw [h1, one_mul]
    rfl
  have hf1_0 : ∀ U : GaugeConfig N L,
      actionCurveDeriv1 β e₀ B 0 U = actionFirstVar β e₀ B U := by
    intro U
    unfold actionCurveDeriv1 actionFirstVar
    simp [TruthMines.Core.unitaryExpCurve_zero]
  have hf2_0 : ∀ U : GaugeConfig N L,
      actionCurveDeriv2 β e₀ B 0 U = actionSecondVar β e₀ B U := by
    intro U
    unfold actionCurveDeriv2 actionSecondVar
    simp [TruthMines.Core.unitaryExpCurve_zero]
  have hint1 : Integrable (fun U : GaugeConfig N L =>
      (actionFirstVar β e₀ B U) ^ 2 * boltzmannWeight β U) (configHaar N L) := by
    have hc : Continuous (fun U : GaugeConfig N L =>
        (actionFirstVar β e₀ B U) ^ 2 * boltzmannWeight β U) := by
      simp_rw [← hf1_0, ← hF0]
      exact ((hf1_cont 0).pow 2).mul (hF_cont 0)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U : GaugeConfig N L =>
      actionSecondVar β e₀ B U * boltzmannWeight β U) (configHaar N L) := by
    have hc : Continuous (fun U : GaugeConfig N L =>
        actionSecondVar β e₀ B U * boltzmannWeight β U) := by
      simp_rw [← hf2_0, ← hF0]
      exact hf2_cont.mul (hF_cont 0)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : (∫ U : GaugeConfig N L,
      (actionFirstVar β e₀ B U) ^ 2 * boltzmannWeight β U ∂(configHaar N L)) -
      (∫ U : GaugeConfig N L,
        actionSecondVar β e₀ B U * boltzmannWeight β U ∂(configHaar N L)) = 0 := by
    rw [← integral_sub hint1 hint2, ← hI2_zero]
    congr 1
    funext U
    rw [hf1_0, hf2_0, hF0, sub_mul]
  unfold wilsonExpectation
  rw [sub_eq_zero.mp hdiff]


end TruthMines.YangMills4DMassGap
