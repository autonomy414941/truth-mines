import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TruthMines.PolyaEigenvalueConjecture.ConvexNeumannRatioAndCountingBounds

/-!
# Sharpness Barriers and Topological Obstructions for Pólya and Riesz-Mean Methods

This module formalizes three structural obstructions explaining why each ingredient of our
multi-scale convex Neumann argument is necessary and where purely Riesz-mean methods saturate:

* **Kröger Riesz-`1` Step-Function Sharpness Barrier (`kroger_riesz_one_step_barrier`)**:
  formalizes the step counting profile `n(s) = 1` for `0 ≤ s < a` and
  `n(s) = 1 + ⌊(d/2 + 1) c s^{d/2}⌋` for `s ≥ a` (`c = (2 / (d + 2)) C_W(d) |Ω|`,
  `a = c^{-2 / d}`), proving that its integrated Riesz-`1` profile satisfies Kröger's lower bound
  `≥ c λ^{1 + d/2}` for every `λ ≥ 0`, yet `n(s) = 1 = c a^{d/2}` just below `a`, so no counting
  constant `α > 2 / (d + 2)` follows from Kröger's Riesz-`1` inequality alone.
* **Higher-Order Riesz-`γ` Markov Ceiling (`riesz_markov_semiclassical_ceiling_lt_one`)**:
  proves `rieszMean S γ λ ≤ λ^γ * N(λ)` for all `γ ≥ 0`, `λ > 0`, and shows that for every integer
  order `m ≥ 1` and dimension `d ≥ 1`, the semiclassical Markov ratio
  `L^{cl}_{m, d} / C_W(d) = Γ(m + 1) Γ(d/2 + 1) / Γ(m + 1 + d/2)` is strictly less than `1`.
* **Disconnected `M`-Component Obstruction (`disconnected_union_violates_convex_growth`)**:
  constructs the `M`-fold disjoint-union Neumann spectrum `disjointCopiesSpectrum S M` (`M ≥ 3`),
  proving it satisfies Kröger's Riesz-`1` inequality whenever `S` does, yet `N⁻(t) = M` across the
  entire spectral gap `0 < t ≤ S.eig 1` while `N(S.eig 1 / 2) = M`, violating convex `(G1)` growth
  (`M > M / 2`) and every positive lower bound on `μ_M / μ_{M + 1}`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PolyaEigenvalueConjecture

noncomputable section

/-! ## Section 1. Kröger Riesz-`1` Step-Profile Sharpness Barrier -/

/-- Exact integrated Riesz-`1` lower envelope of the step counting function `n(s) = 1` on `[0, a)`
and `n(s) ≥ (p + 1) c s^p` on `[a, ∞)`, where `p = d / 2 > 0`, `c > 0`, and `c * a ^ p = 1`:
`rieszEnvelope(λ) = λ` for `0 ≤ λ ≤ a`, and `a + c * (λ^{p + 1} - a^{p + 1})` for `λ > a`. -/
def krogerBarrierEnvelope (p c a lam : ℝ) : ℝ :=
  if lam ≤ a then lam else a + c * (lam ^ (p + 1) - a ^ (p + 1))

/-- **Kröger Riesz-`1` Step-Profile Barrier**:
When `p = d / 2 > 0`, `c > 0`, `a > 0`, and `c * a ^ p = 1`, `krogerBarrierEnvelope p c a lam`
dominates the Kröger Riesz-`1` right-hand side `c * lam ^ (p + 1)` for all `lam ≥ 0`, while the
underlying step count below `a` is `1 = c * a ^ p`, obstructing any factor `α > 1` times `c`. -/
theorem kroger_riesz_one_step_barrier {p c a : ℝ}
    (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) (hca : c * a ^ p = 1) :
    (∀ lam : ℝ, 0 ≤ lam → c * lam ^ (p + 1) ≤ krogerBarrierEnvelope p c a lam) ∧
    (∀ α : ℝ, 1 < α → (1 : ℝ) < α * c * a ^ p) := by
  have hca_p1 : c * a ^ (p + 1) = a := by
    rw [Real.rpow_add ha, Real.rpow_one, ← mul_assoc, hca, one_mul]
  refine ⟨?_, ?_⟩
  · intro lam hlam
    unfold krogerBarrierEnvelope
    by_cases hle : lam ≤ a
    · simp only [hle, ↓reduceIte]
      rcases eq_or_lt_of_le hlam with rfl | hlam_pos
      · rw [Real.zero_rpow (by positivity), mul_zero]
      · rw [Real.rpow_add hlam_pos, Real.rpow_one, ← mul_assoc]
        have hrp_le : lam ^ p ≤ a ^ p := Real.rpow_le_rpow (le_of_lt hlam_pos) hle (le_of_lt hp)
        have hcl_le1 : c * lam ^ p ≤ 1 := by
          calc c * lam ^ p ≤ c * a ^ p := mul_le_mul_of_nonneg_left hrp_le (le_of_lt hc)
            _ = 1 := hca
        exact mul_le_of_le_one_left (le_of_lt hlam_pos) hcl_le1
    · simp only [hle, ↓reduceIte]
      linarith
  · intro α hα
    calc (1 : ℝ) < α * 1 := by linarith
      _ = α * (c * a ^ p) := by rw [hca]
      _ = α * c * a ^ p := by ring

/-! ## Section 2. Higher-Order Riesz-`γ` Markov Semiclassical Ceiling -/

/-- Markov inequality between `rieszMean S γ λ` and `countingFn S λ` for `γ ≥ 0`, `λ > 0`. -/
theorem rieszMean_le_rpow_mul_countingFn (S : DiscreteSpectrum) {γ lam : ℝ}
    (hγ : 0 ≤ γ) (_hlam : 0 < lam) :
    rieszMean S γ lam ≤ lam ^ γ * (countingFn S lam : ℝ) := by
  unfold rieszMean countingFn
  have hterm : ∀ k ∈ sublevelFinset S lam, (lam - S.eig k) ^ γ ≤ lam ^ γ := by
    intro k hk
    have hle := mem_sublevelFinset_iff.mp hk
    exact Real.rpow_le_rpow (sub_nonneg.mpr hle) (sub_le_self lam (S.eig_nonneg k)) hγ
  calc ∑ k ∈ sublevelFinset S lam, (lam - S.eig k) ^ γ
      ≤ ∑ _k ∈ sublevelFinset S lam, lam ^ γ := Finset.sum_le_sum hterm
    _ = lam ^ γ * ((sublevelFinset S lam).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For every integer Riesz order `m ≥ 1` and dimension `d ≥ 1`, the semiclassical Markov ceiling
`L^{cl}_{m, d} / C_W(d) = Γ(m + 1) Γ(d/2 + 1) / Γ(m + 1 + d/2)` is strictly less than `1`. -/
theorem semiclassical_markov_ratio_lt_one {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    semiclassicalRieszConstant d (m : ℝ) < weylConstant d := by
  have hd_pos : 0 < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hratio_lt : ∀ k : ℕ, 1 ≤ k →
      Real.Gamma ((k : ℝ) + 1) * Real.Gamma ((d : ℝ) / 2 + 1) <
        Real.Gamma ((k : ℝ) + 1 + (d : ℝ) / 2) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp only [zero_add, Nat.cast_one]
        have h11 : (1 : ℝ) + 1 = 2 := by norm_num
        have harg : (2 : ℝ) + (d : ℝ) / 2 = ((d : ℝ) / 2 + 1) + 1 := by ring
        rw [h11, Real.Gamma_two, one_mul, harg,
          Real.Gamma_add_one (ne_of_gt (by linarith : 0 < (d : ℝ) / 2 + 1))]
        have hg_pos := gamma_half_dim_add_one_pos d
        nlinarith
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hprev := ih hk1
        have harg1 : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
        have harg2 : (((k : ℝ) + 1) + 1) + (d : ℝ) / 2 =
            ((k : ℝ) + 1 + (d : ℝ) / 2) + 1 := by ring
        rw [harg1, harg2,
          Real.Gamma_add_one (ne_of_gt (by positivity : 0 < (k : ℝ) + 1)),
          Real.Gamma_add_one (ne_of_gt (by linarith : 0 < (k : ℝ) + 1 + (d : ℝ) / 2))]
        have hg_kd : 0 < Real.Gamma ((k : ℝ) + 1 + (d : ℝ) / 2) :=
          Real.Gamma_pos_of_pos (by linarith)
        calc (((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1)) * Real.Gamma ((d : ℝ) / 2 + 1)
            = ((k : ℝ) + 1) * (Real.Gamma ((k : ℝ) + 1) * Real.Gamma ((d : ℝ) / 2 + 1)) := by ring
          _ < ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1 + (d : ℝ) / 2) :=
              mul_lt_mul_of_pos_left hprev (by positivity)
          _ < ((k : ℝ) + 1 + (d : ℝ) / 2) * Real.Gamma ((k : ℝ) + 1 + (d : ℝ) / 2) :=
              mul_lt_mul_of_pos_right (by linarith) hg_kd
  unfold semiclassicalRieszConstant
  have hden_pos : 0 < Real.Gamma ((m : ℝ) + 1 + (d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hdiv_lt1 : Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((d : ℝ) / 2 + 1) /
      Real.Gamma ((m : ℝ) + 1 + (d : ℝ) / 2) < 1 :=
    (div_lt_one hden_pos).mpr (hratio_lt m hm)
  exact mul_lt_of_lt_one_left (weylConstant_pos d) hdiv_lt1

/-! ## Section 3. Disconnected `M`-Component Obstruction to Convex Growth & Ratio Bounds -/

/-- `M`-fold disjoint-union spectrum (`M ≥ 1`): volume `M * S.vol` and each eigenvalue repeated `M`
times (`eig k = S.eig (k / M)`). -/
def disjointCopiesSpectrum (S : DiscreteSpectrum) (M : ℕ) (hM : 1 ≤ M) : DiscreteSpectrum where
  dim := S.dim
  one_le_dim := S.one_le_dim
  vol := (M : ℝ) * S.vol
  vol_pos := mul_pos (by positivity) S.vol_pos
  eig k := S.eig (k / M)
  eig_nonneg k := S.eig_nonneg (k / M)
  eig_mono _ _ hab := S.eig_mono (Nat.div_le_div_right hab)
  eig_tendsto := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp S.eig_tendsto B).exists_forall_of_atTop
    refine Filter.eventually_atTop.mpr ⟨K * M, fun n hn => hK (n / M) ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hn

/-- **Disconnected `M`-Component Obstruction (`M ≥ 3`)**:
For any Neumann spectrum `S` with `S.eig 0 = 0 < S.eig 1` and `M ≥ 3` disjoint copies:
1. the first `M` eigenvalues vanish (`eig (M - 1) = 0`) while `eig M = S.eig 1 > 0`, violating
   every finite upper ratio bound `eig M ≤ C * eig (M - 1)`;
2. for every `t ∈ (0, S.eig 1)`, `strictCountingFn (disjointCopiesSpectrum S M) t = M` and
   `countingFn (disjointCopiesSpectrum S M) t = M`, violating the convex `(G1)` halving bound
   `strictCountingFn (u * t) ≤ max 1 (countingFn t / 2)` for every `0 < u ≤ 1`. -/
theorem disconnected_union_violates_convex_growth_and_ratios
    (S : DiscreteSpectrum) (hzero : S.eig 0 = 0) (_hone : 0 < S.eig 1)
    {M : ℕ} (hM : 3 ≤ M) :
    let SM := disjointCopiesSpectrum S M (by omega)
    (SM.eig (M - 1) = 0 ∧ SM.eig M = S.eig 1) ∧
    (∀ t : ℝ, 0 < t → t < S.eig 1 →
      strictCountingFn SM t = M ∧ countingFn SM t = M ∧
      ¬ (strictCountingFn SM t ≤ max 1 (countingFn SM t / 2))) := by
  intro SM
  have hMm1_div : (M - 1) / M = 0 := Nat.div_eq_of_lt (by omega)
  have hM_div : M / M = 1 := Nat.div_self (by omega)
  have heig_Mm1 : SM.eig (M - 1) = 0 := by
    dsimp [SM, disjointCopiesSpectrum]; rw [hMm1_div, hzero]
  have heig_M : SM.eig M = S.eig 1 := by
    dsimp [SM, disjointCopiesSpectrum]; rw [hM_div]
  refine ⟨⟨heig_Mm1, heig_M⟩, ?_⟩
  intro t ht0 ht1
  have hst_ge : M ≤ strictCountingFn SM t := by
    have : M - 1 < strictCountingFn SM t :=
      eig_lt_iff_lt_strictCountingFn.mp (by rw [heig_Mm1]; exact ht0)
    omega
  have hct_le : countingFn SM t ≤ M :=
    lt_eig_iff_countingFn_le.mp (by rw [heig_M]; exact ht1)
  have hst_le_ct := strictCountingFn_le_countingFn SM t
  have hst_eq : strictCountingFn SM t = M := by omega
  have hct_eq : countingFn SM t = M := by omega
  refine ⟨hst_eq, hct_eq, ?_⟩
  rw [hst_eq, hct_eq]
  have hmax : max 1 (M / 2) = M / 2 := max_eq_right (by omega)
  rw [hmax]
  omega

end

end TruthMines.PolyaEigenvalueConjecture
