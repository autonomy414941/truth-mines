import TruthMines.FanoThreefold43Manin.Torsor
import TruthMines.FanoThreefold43Manin.PeyreConstant
import TruthMines.FanoThreefold43Manin.ThinFibers
import TruthMines.FanoThreefold43Manin.ZariskiComplement
import TruthMines.FanoThreefold43Manin.ConeAssembly

/-!
# Thin-Set Manin–Peyre Asymptotic and Zariski-Open Peyre Excess for Smooth Fano Threefold No. 4-3

Let `X = Bl_C(ℙ¹_ℚ × ℙ¹_ℚ × ℙ¹_ℚ)` be Mori–Mukai smooth Fano threefold **No. 4-3**, where
`C = {([s : t], [s : t], [s² : t²]) : [s : t] ∈ ℙ¹_ℚ} = V(x₀ y₁ - x₁ y₀, x₀ y₀ z₁ - x₁ y₁ z₀)`
(`(-K_X)³ = 30`, `ρ(X) = ρ(X_ℚ̄) = 4`, `Aut⁰(X_ℚ̄) ≅ 𝔾_m` of dimension `1 < 3`, complexity `2`),
polarized by the `ℤ`-saturated `20`-section very ample anticanonical embedding `Ψ : X ↪ ℙ¹⁹_ℚ`
(`anticanonicalHeight`), and let

`Z_LST(X) = Z_a(X) ∪ { P ∈ X(ℚ) : IsSquare (z₀ z₁) }` (`InThinLST`)

be the explicit thin Lehmann–Sengupta–Tanimoto exceptional set derived for this `ℚ`-model from
Runxuan Gao (*The geometric exceptional set for Fano threefolds*, `arXiv:2610.23024`, Proposition 5.2,
Lemma 5.5, Theorem 5.7, and Lemma 6.1; cf. Table 1 and Theorem 6.4).

This module proves:

1. **Strict positivity of Peyre's Tamagawa constant (`peyreConstant_pos`)**:
   `0 < peyreConstant`, where
   `peyreConstant = (5 / 144) · ω_∞(X(ℝ)) · ∏_p (1 - p⁻¹)⁴ (p + 1)(p² + 3 p + 1) / p³`.
2. **Thin-set Manin–Peyre quantitative formula (`fano43_thin_manin_peyre_error`)**:
   `∃ C > 0, ∀ B ≥ 3, |#(thinComplementBoundedHeight B) - c_Peyre(X) B (log B)³| ≤ C B (log B)² (log log B)²`.
3. **Thin-set Manin–Peyre asymptotic (`fano43_thin_manin_peyre_asymptotic`)**:
   `#(thinComplementBoundedHeight B) / (B (log B)³) → c_Peyre(X)` as `B → ∞`.
4. **Failure of Zariski-open Manin–Peyre with Peyre's constant (`fano43_zariski_open_peyre_excess`)**:
   For **every** subset `U ⊆ X(ℚ)` containing a non-empty principal projective open
   (`ContainsNonemptyZariskiOpen U`), selecting a smooth split square fiber `S_{[a² : 1]}` (`a ≥ 1`)
   on which the witnessing homogeneous polynomial is not identically zero yields `c_U > 0` such that
   eventually `#(zariskiOpenBoundedHeight U B) ≥ (c_Peyre(X) + c_U) B (log B)³`, refuting the
   Zariski-open Manin–Peyre prediction with Peyre's leading constant `c_Peyre(X)` (an aggregate upper
   bound across infinitely many split square fibers on line-free open subsets is not proved here).
-/

open Filter
open scoped Topology

noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-- **Strict Positivity of Peyre's Constant for Smooth Fano Threefold No. 4-3**:
`c_Peyre(X) = (5 / 144) · ω_∞(X(ℝ)) · ∏_p τ_p(X) > 0`. -/
theorem peyreConstant_pos : 0 < peyreConstant := peyreConstant_pos_impl

/-- **Quantitative Thin-Set Manin–Peyre Formula for Smooth Fano Threefold No. 4-3**:
Counting rational points `P ∈ X(ℚ) \ Z_LST(X)` of anticanonical height `H_{-K_X}(P) ≤ B` outside the
thin Lehmann–Sengupta–Tanimoto exceptional set satisfies
`|N(X(ℚ) \ Z_LST(X), B) - c_Peyre(X) B (log B)³| = O(B (log B)² (log log B)²)` for all `B ≥ 3`. -/
theorem fano43_thin_manin_peyre_error :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 3 ≤ B →
      |((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3| ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 :=
  fano43_thin_manin_peyre_error_impl

private lemma tendsto_log_log_sq_div_log :
    Tendsto (fun B : ℝ => (Real.log (Real.log B)) ^ 2 / Real.log B) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
    have hp := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
    simpa using hp
  exact h1.comp Real.tendsto_log_atTop

/-- **Thin-Set Manin–Peyre Asymptotic for Smooth Fano Threefold No. 4-3**:
`N(X(ℚ) \ Z_LST(X), B) / (B (log B)³) → c_Peyre(X)` as `B → ∞`. -/
theorem fano43_thin_manin_peyre_asymptotic :
    Tendsto
      (fun B : ℝ => ((thinComplementBoundedHeight B).ncard : ℝ) / (B * (Real.log B) ^ 3))
      atTop (𝓝 peyreConstant) := by
  obtain ⟨C, hC_pos, herr⟩ := fano43_thin_manin_peyre_error
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun B : ℝ => C * ((Real.log (Real.log B)) ^ 2 / Real.log B))
      atTop (𝓝 0) := by
    simpa using tendsto_log_log_sq_div_log.const_mul C
  have hev1 : ∀ᶠ B : ℝ in atTop,
      dist (C * ((Real.log (Real.log B)) ^ 2 / Real.log B)) 0 < ε :=
    (Metric.tendsto_nhds.mp hlim) ε hε
  filter_upwards [hev1, eventually_ge_atTop (3 : ℝ)] with B hB_lt hB3
  have hB_pos : 0 < B := by linarith
  have hlog_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hden_pos : 0 < B * (Real.log B) ^ 3 := mul_pos hB_pos (pow_pos hlog_pos 3)
  rw [Real.dist_eq]
  have hdiv : |((thinComplementBoundedHeight B).ncard : ℝ) / (B * (Real.log B) ^ 3) -
        peyreConstant| =
      |((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3| /
        (B * (Real.log B) ^ 3) := by
    have hne : B * (Real.log B) ^ 3 ≠ 0 := hden_pos.ne'
    have hsub : ((thinComplementBoundedHeight B).ncard : ℝ) / (B * (Real.log B) ^ 3) -
        peyreConstant =
      (((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3) /
        (B * (Real.log B) ^ 3) := by
      field_simp [hne]
    rw [hsub, abs_div, abs_of_pos hden_pos]
  rw [hdiv]
  have hbound :
      |((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3| /
        (B * (Real.log B) ^ 3) ≤
      C * ((Real.log (Real.log B)) ^ 2 / Real.log B) := by
    calc |((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3| /
            (B * (Real.log B) ^ 3)
        ≤ (C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2) / (B * (Real.log B) ^ 3) :=
          div_le_div_of_nonneg_right (herr B hB3) hden_pos.le
      _ = C * ((Real.log (Real.log B)) ^ 2 / Real.log B) := by
          have hB_ne : B ≠ 0 := hB_pos.ne'
          have hlog_ne : Real.log B ≠ 0 := hlog_pos.ne'
          field_simp [hB_ne, hlog_ne]
  have hnonneg : 0 ≤ C * ((Real.log (Real.log B)) ^ 2 / Real.log B) :=
    mul_nonneg hC_pos.le (div_nonneg (sq_nonneg _) hlog_pos.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hB_lt
  exact lt_of_le_of_lt hbound hB_lt

/-- **Failure of Zariski-Open Manin–Peyre with Peyre's Constant on Smooth Fano Threefold No. 4-3**:
For every subset `U ⊆ X(ℚ)` containing a non-empty principal projective open
(`ContainsNonemptyZariskiOpen U`), selecting one smooth split square fiber `S_{[a² : 1]}` (`a ≥ 1`,
where `[a² : 1] ∉ {[1 : 0], [0 : 1]}`) on which the witnessing homogeneous polynomial does not vanish
identically (`thin_split_fiber_zariski_open_lower_bound`) yields `≥ 2 c_U B (log B)³` thin points in
`U ∩ InThinLST` off the accumulating `-K_X`-lines, forcing
`#(zariskiOpenBoundedHeight U B) ≥ (c_Peyre(X) + c_U) B (log B)³` eventually and refuting the
Zariski-open Manin–Peyre prediction with Peyre's constant `c_Peyre(X)`. -/
theorem fano43_zariski_open_peyre_excess :
    ∀ {U : Set Fano43Point}, ContainsNonemptyZariskiOpen U →
      ∃ c_U : ℝ, 0 < c_U ∧
        ∀ᶠ B : ℝ in atTop,
          (peyreConstant + c_U) * B * (Real.log B) ^ 3 ≤
            ((zariskiOpenBoundedHeight U B).ncard : ℝ) := by
  intro U hU
  obtain ⟨c_U, hc_pos, hev_thin⟩ := thin_split_fiber_zariski_open_lower_bound hU
  obtain ⟨C_main, hCm_pos, herr_main⟩ := fano43_thin_manin_peyre_error
  obtain ⟨C_zar, hCz_pos, herr_zar⟩ := thinComplement_zariskiClosed_le hU
  refine ⟨c_U, hc_pos, ?_⟩
  have hlim :
      Tendsto (fun B : ℝ => (C_main + C_zar) * ((Real.log (Real.log B)) ^ 2 / Real.log B))
        atTop (𝓝 0) := by
    simpa using tendsto_log_log_sq_div_log.const_mul (C_main + C_zar)
  have hev_small :
      ∀ᶠ B : ℝ in atTop,
        dist ((C_main + C_zar) * ((Real.log (Real.log B)) ^ 2 / Real.log B)) 0 < c_U :=
    (Metric.tendsto_nhds.mp hlim) c_U hc_pos
  filter_upwards [hev_thin, hev_small, eventually_ge_atTop (3 : ℝ)] with B hthin hsmall hB3
  have hB_pos : 0 < B := by linarith
  have hlog_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hCsum_pos : 0 < C_main + C_zar := add_pos hCm_pos hCz_pos
  have hratio_nn : 0 ≤ (C_main + C_zar) * ((Real.log (Real.log B)) ^ 2 / Real.log B) :=
    mul_nonneg hCsum_pos.le (div_nonneg (sq_nonneg _) hlog_pos.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn] at hsmall
  have herr_le_cU :
      (C_main + C_zar) * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 ≤
        c_U * B * (Real.log B) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hsmall.le
      (mul_pos hB_pos (pow_pos hlog_pos 3)).le
    have hlog_ne : Real.log B ≠ 0 := hlog_pos.ne'
    have hlhs :
        (C_main + C_zar) * ((Real.log (Real.log B)) ^ 2 / Real.log B) *
          (B * (Real.log B) ^ 3) =
        (C_main + C_zar) * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
      field_simp [hlog_ne]
    rw [hlhs] at hmul
    linarith
  have hfin_all : { P : Fano43Point | anticanonicalHeight P ≤ B }.Finite := northcott_finite B
  set S_open : Set Fano43Point := { P ∈ thinComplementBoundedHeight B | P ∈ U }
  set S_closed : Set Fano43Point := { P ∈ thinComplementBoundedHeight B | P ∉ U }
  set S_thin : Set Fano43Point := { P ∈ zariskiOpenBoundedHeight U B | InThinLST P }
  have hS_open_fin : S_open.Finite := hfin_all.subset fun _ h => h.1.2
  have hS_closed_fin : S_closed.Finite := hfin_all.subset fun _ h => h.1.2
  have hS_thin_fin : S_thin.Finite := hfin_all.subset fun _ h => h.1.2
  have hzar_fin : (zariskiOpenBoundedHeight U B).Finite := zariskiOpenBoundedHeight_finite U B
  have hpart_comp : thinComplementBoundedHeight B = S_open ∪ S_closed := by
    ext P
    simp only [S_open, S_closed, Set.mem_union, Set.mem_sep_iff]
    by_cases hPU : P ∈ U <;> simp [hPU]
  have hdisj_comp : Disjoint S_open S_closed := by
    rw [Set.disjoint_left]
    intro P h1 h2
    exact h2.2 h1.2
  have hcard_comp :
      (thinComplementBoundedHeight B).ncard = S_open.ncard + S_closed.ncard := by
    rw [hpart_comp, Set.ncard_union_eq hdisj_comp hS_open_fin hS_closed_fin]
  have hdisj_U : Disjoint S_open S_thin := by
    rw [Set.disjoint_left]
    intro P h1 h2
    exact h1.1.1 h2.2
  have hsub_U : S_open ∪ S_thin ⊆ zariskiOpenBoundedHeight U B := by
    intro P hP
    rcases hP with h1 | h2
    · exact ⟨h1.2, h1.1.2⟩
    · exact h2.1
  have hcard_U :
      S_open.ncard + S_thin.ncard ≤ (zariskiOpenBoundedHeight U B).ncard := by
    rw [← Set.ncard_union_eq hdisj_U hS_open_fin hS_thin_fin]
    exact Set.ncard_le_ncard hsub_U hzar_fin
  have hcard_comp_r :
      ((thinComplementBoundedHeight B).ncard : ℝ) =
        (S_open.ncard : ℝ) + (S_closed.ncard : ℝ) := by
    exact_mod_cast hcard_comp
  have hcard_U_r :
      (S_open.ncard : ℝ) + (S_thin.ncard : ℝ) ≤
        ((zariskiOpenBoundedHeight U B).ncard : ℝ) := by
    exact_mod_cast hcard_U
  have hmain_lb :
      peyreConstant * B * (Real.log B) ^ 3 -
          C_main * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 ≤
        ((thinComplementBoundedHeight B).ncard : ℝ) := by
    have habs := (abs_le.mp (herr_main B hB3)).1
    linarith
  have hzar_ub :
      (S_closed.ncard : ℝ) ≤
        C_zar * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 :=
    herr_zar B hB3
  linarith

end TruthMines.FanoThreefold43Manin

end
