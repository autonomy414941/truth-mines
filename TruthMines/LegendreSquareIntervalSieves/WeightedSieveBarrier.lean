import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Level-`1/2` Jurkat–Richert Weighted-Sieve Obstructions for `P₂` Between Squares

Machine-verified obstruction theorems explaining why the explicit weighted linear-sieve framework of
Dudek–Johnston (`arXiv:2501.18048`, Kuhn step weights, `Ω(a) ≤ 4`) and Campbell
(`arXiv:2603.10356v2`, *J. Number Theory* 2026, Richert logarithmic weights, `Ω(a) ≤ 3`) cannot
certify `2`-almost primes (`Ω(a) ≤ 2`, and a fortiori primes `Ω(a) = 1`) in Legendre intervals
`(n^2, (n + 1)^2)`:

1. **Level-`1/2` Continuous & Jump-Permitting Step-Weight Linear-Sieve Barriers
   (`weightedSieveMainTerm_nonpos_le_half`, `kuhn_weightedSieveMainTerm_nonpos_le_half`,
   `kuhn_interior_weightedSieveMainTerm_nonpos_le_half`)**:
   Because `|(n^2, (n + 1)^2) ∩ ℤ| = 2n ≍ 2 X^{1/2}`, any linear sieve controlling individual
   congruence remainders operates at logarithmic distribution level `θ = 1/2 - α ≤ 1/2`. Across
   Campbell's explicit linear-sieve regime `0 < k₁ * θ ≤ 4` (`k₁ ≤ 8` at `θ = 1/2`), every
   non-negative `P₂`-admissible additive weight profile `ψ` that is continuous on `[1/k₁, θ]` and
   subinterval-integrable against `F(k₁(θ - u)) / u` has asymptotic weighted linear-sieve main term
   `≤ 0`. Moreover, permitting the jump discontinuity at `uCut`, every subinterval-integrable Kuhn
   step weight `kuhnWeight uCut c` (`1/3 < uCut ≤ θ`, `c > 0`)—and unconditionally every
   **interior** Kuhn cutoff `1/3 < uCut < θ` whenever `F` is continuous on `(0, ∞)` (such as
   `jrUpperExplicit eGamma`)—has nonpositive main term `≤ 0` (whereas a non-integrable boundary
   cutoff `uCut = θ` diverges like `1/(θ - u)` at `u = θ`).
2. **Strict Negativity for Richert's Logarithmic Sieve (`richert_weightedSieveMainTerm_lt_zero`)**:
   For Richert's logarithmic weights `ψ(u) = max 0 (1 - k₂ * u)` (`λ = 3 - k₂`, `1/k₁ < 1/k₂ ≤ θ ≤ 1/2`,
   `k₂ < 3`), the asymptotic linear-sieve main term is **strictly negative (`< 0`)** throughout
   `0 < k₁ * θ ≤ 4`.
3. **Large-`k₁` Asymptotic Divergence Barrier (`weightedSieveMainTerm_lt_zero_of_large_sifting`)**:
   Lowering the sifting threshold `z = X^{1/k₁}` (`k₁ → ∞`) cannot bypass the `k₁ ≤ 8` barrier:
   for every `θ ∈ [1/3, 1/2]` and every `k₁ > 2 * Real.exp 2 / (1 - θ)` (`k₁ > 4 e² ≈ 29.56` at
   `θ = 1/2`), `P₂`-admissibility on `(u, u, 1 - 2u)` forces `ψ(u) ≥ λ / 2` on `[1/k₁, (1 - θ)/2]`,
   driving the weighted linear-sieve main term strictly below `0` and toward `-∞`.
4. **Square-vs.-Cube Distribution Dichotomy (`richert_cube_level_two_thirds_pos`)**:
   At the cube-interval distribution level `θ = 2/3` (`|(n^3, (n + 1)^3) ∩ ℤ| ≍ 3 X^{2/3}`), the
   exact same Richert weighted linear-sieve functional achieves the strictly positive value
   `(3 / 2) * log 3 - log (12288 / 3125) > 0` (`12288^2 = 150,994,944 < 263,671,875 = 27 * 3125^2`)
   at `(k₁, k₂) = (6, 5/2)`, quantitatively explaining why Richert's weighted linear sieve proves
   `Ω(a) ≤ 2` between consecutive cubes (Johnston–Sorenson–Thomas–Webster 2026) while failing
   identically between consecutive squares.
-/

set_option autoImplicit false

namespace TruthMines.LegendreSquareIntervalSieves

open MeasureTheory Set

/-- **`P₂`-Admissible Additive Sieve Weight Profile**:
A non-negative penalty profile `ψ : ℝ → ℝ` supported below the distribution level `θ`
(`ψ u = 0` for `u ≥ θ`) such that every `3`-almost prime exponent triple `u₁ + u₂ + u₃ = 1` with
`uᵢ ≥ 1 / k₁` satisfies `λ ≤ ψ u₁ + ψ u₂ + ψ u₃`. -/
structure IsPTwoAdmissibleWeight (k₁ θ lam : ℝ) (ψ : ℝ → ℝ) : Prop where
  nonneg : ∀ u : ℝ, 0 ≤ ψ u
  supp_lt_theta : ∀ u : ℝ, θ ≤ u → ψ u = 0
  three_factor_cover :
    ∀ u₁ u₂ u₃ : ℝ, 1 / k₁ ≤ u₁ → 1 / k₁ ≤ u₂ → 1 / k₁ ≤ u₃ →
      u₁ + u₂ + u₃ = 1 → lam ≤ ψ u₁ + ψ u₂ + ψ u₃

/-- **Richert's Logarithmic Sieve Weight** (`Richert 1969`; `Campbell arXiv:2603.10356v2`, §3):
`ψ(u) = max 0 (1 - k₂ * u)` with threshold `λ = 3 - k₂`. -/
noncomputable def richertWeight (k₂ u : ℝ) : ℝ :=
  max 0 (1 - k₂ * u)

/-- **Kuhn's Step Sieve Weight** (`Kuhn 1954`; `Dudek–Johnston arXiv:2501.18048`):
`ψ(u) = c` on `(-∞, uCut)` and `0` on `[uCut, ∞)`. -/
noncomputable def kuhnWeight (uCut c u : ℝ) : ℝ :=
  if u < uCut then c else 0

theorem continuous_richertWeight (k₂ : ℝ) : Continuous (richertWeight k₂) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))

theorem richertWeight_isPTwoAdmissible {k₁ k₂ θ : ℝ}
    (hk₂_pos : 0 < k₂) (hsupp : 1 / k₂ ≤ θ) :
    IsPTwoAdmissibleWeight k₁ θ (3 - k₂) (richertWeight k₂) where
  nonneg _ := le_max_left 0 _
  supp_lt_theta u hu := by
    unfold richertWeight
    have h1 : 1 ≤ k₂ * u := by
      have hle : 1 / k₂ ≤ u := le_trans hsupp hu
      rwa [div_le_iff₀ hk₂_pos, mul_comm] at hle
    exact max_eq_left (by linarith)
  three_factor_cover u₁ u₂ u₃ _ _ _ hsum := by
    have h1 : 1 - k₂ * u₁ ≤ richertWeight k₂ u₁ := le_max_right 0 _
    have h2 : 1 - k₂ * u₂ ≤ richertWeight k₂ u₂ := le_max_right 0 _
    have h3 : 1 - k₂ * u₃ ≤ richertWeight k₂ u₃ := le_max_right 0 _
    have hmul : k₂ * u₁ + k₂ * u₂ + k₂ * u₃ = k₂ := by
      rw [← mul_add, ← mul_add, hsum, mul_one]
    linarith

theorem kuhnWeight_isPTwoAdmissible {k₁ θ uCut : ℝ}
    (hCut_hi : uCut ≤ θ) (hCut_lo : (1 : ℝ) / 3 < uCut) :
    IsPTwoAdmissibleWeight k₁ θ 1 (kuhnWeight uCut 1) where
  nonneg u := by
    unfold kuhnWeight
    split_ifs <;> norm_num
  supp_lt_theta u hu := by
    unfold kuhnWeight
    have : ¬ u < uCut := not_lt.mpr (le_trans hCut_hi hu)
    simp [this]
  three_factor_cover u₁ u₂ u₃ _ _ _ hsum := by
    unfold kuhnWeight
    by_cases h1 : u₁ < uCut
    · have h2 : 0 ≤ (if u₂ < uCut then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h3 : 0 ≤ (if u₃ < uCut then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      simp [h1]; linarith
    · by_cases h2 : u₂ < uCut
      · have h3 : 0 ≤ (if u₃ < uCut then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        simp [h1, h2]; linarith
      · have h3 : u₃ < uCut := by linarith
        simp [h1, h2, h3]

/-- **Jurkat–Richert Linear-Sieve Envelope** (`Campbell arXiv:2603.10356v2`, Lemmas 2.2–2.3). -/
structure JurkatRichertEnvelope (eGamma : ℝ) (F f : ℝ → ℝ) : Prop where
  eGamma_pos : 0 < eGamma
  f_le_zero_of_le_two : ∀ s : ℝ, 0 < s → s ≤ 2 → f s ≤ 0
  f_le_log_of_le_four : ∀ s : ℝ, 2 < s → s ≤ 4 → f s ≤ 2 * eGamma * Real.log (s - 1) / s
  f_le_one : ∀ s : ℝ, 0 < s → f s ≤ 1
  F_ge_inv : ∀ s : ℝ, 0 < s → 2 * eGamma / s ≤ F s
  F_ge_one : ∀ s : ℝ, 0 < s → 1 ≤ F s

noncomputable def jrLowerExplicit (eGamma s : ℝ) : ℝ :=
  if s ≤ 2 then 0
  else if s ≤ 4 then min 1 (2 * eGamma * Real.log (s - 1) / s)
  else 1

noncomputable def jrUpperExplicit (eGamma s : ℝ) : ℝ :=
  max 1 (2 * eGamma / s)

theorem jrExplicit_satisfies_envelope {eGamma : ℝ} (he : 0 < eGamma) :
    JurkatRichertEnvelope eGamma (jrUpperExplicit eGamma) (jrLowerExplicit eGamma) where
  eGamma_pos := he
  f_le_zero_of_le_two s _ hs2 := by simp [jrLowerExplicit, hs2]
  f_le_log_of_le_four s hs2 hs4 := by
    have hnot : ¬ s ≤ 2 := not_le.mpr hs2
    simp [jrLowerExplicit, hnot, hs4]
  f_le_one s _ := by
    unfold jrLowerExplicit
    split_ifs <;> simp
  F_ge_inv _ _ := le_max_right 1 _
  F_ge_one _ _ := le_max_left 1 _

/-- **Asymptotic Weighted Linear-Sieve Main-Term Density** (in units of `|𝒜| / log X`). -/
noncomputable def weightedSieveMainTerm
    (eGamma : ℝ) (F f : ℝ → ℝ) (θ k₁ lam : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  lam * k₁ * eGamma⁻¹ * f (k₁ * θ) -
    k₁ * eGamma⁻¹ * ∫ u in (1 / k₁)..θ, ψ u * F (k₁ * (θ - u)) / u

private lemma integral_inv_mul_sub_theta {k₁ θ : ℝ}
    (hk₁ : 0 < k₁) (hθ : 0 < θ) (hs2 : 2 < k₁ * θ) :
    (∫ u in (1 / k₁)..(θ - 1 / k₁), (1 : ℝ) / (u * (θ - u))) =
      (2 / θ) * Real.log (k₁ * θ - 1) := by
  have hk₁_inv_pos : 0 < 1 / k₁ := div_pos one_pos hk₁
  have hab : 1 / k₁ < θ - 1 / k₁ := by
    have h2lt : 2 / k₁ < θ := (div_lt_iff₀ hk₁).mpr (by linarith [show θ * k₁ = k₁ * θ by ring])
    have h2eq : (2 : ℝ) / k₁ = 1 / k₁ + 1 / k₁ := by ring
    linarith
  let G : ℝ → ℝ := fun u => (1 / θ) * (Real.log u - Real.log (θ - u))
  have hderiv : ∀ u ∈ Set.uIcc (1 / k₁) (θ - 1 / k₁),
      HasDerivAt G (1 / (u * (θ - u))) u := by
    intro u hu
    rw [Set.uIcc_of_le (le_of_lt hab), Set.mem_Icc] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hk₁_inv_pos hu.1
    have hθu_pos : 0 < θ - u := by linarith [hu.2]
    have hd1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log (ne_of_gt hu_pos)
    have hd_sub : HasDerivAt (fun x => θ - x) (-1) u := by
      convert (hasDerivAt_const u θ).sub (hasDerivAt_id u) using 1
      · ext x; simp
      · norm_num
    have hd2 : HasDerivAt (fun x => Real.log (θ - x)) ((θ - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log (ne_of_gt hθu_pos)).comp u hd_sub
    have hdG := (hd1.sub hd2).const_mul (1 / θ)
    convert hdG using 1
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hθu_ne : θ - u ≠ 0 := ne_of_gt hθu_pos
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    field_simp
    ring
  have hcont : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (θ - u)))
      (Set.uIcc (1 / k₁) (θ - 1 / k₁)) := by
    rw [Set.uIcc_of_le (le_of_lt hab)]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro u hu
    rw [Set.mem_Icc] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hk₁_inv_pos hu.1
    have hθu_pos : 0 < θ - u := by linarith [hu.2]
    exact mul_ne_zero (ne_of_gt hu_pos) (ne_of_gt hθu_pos)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [G]
  have hsub_eq : θ - (θ - 1 / k₁) = 1 / k₁ := by ring
  rw [hsub_eq]
  have hpos_num : 0 < θ - 1 / k₁ := lt_trans hk₁_inv_pos hab
  have hlog_diff : Real.log (θ - 1 / k₁) - Real.log (1 / k₁) = Real.log (k₁ * θ - 1) := by
    rw [← Real.log_div (ne_of_gt hpos_num) (ne_of_gt hk₁_inv_pos)]
    congr 1
    have hk_ne : k₁ ≠ 0 := ne_of_gt hk₁
    field_simp
  have hlin : (1 / θ) * (Real.log (θ - 1 / k₁) - Real.log (1 / k₁)) -
      (1 / θ) * (Real.log (1 / k₁) - Real.log (θ - 1 / k₁)) =
      (2 / θ) * (Real.log (θ - 1 / k₁) - Real.log (1 / k₁)) := by ring
  rw [hlin, hlog_diff]

/-- **Level-`1/2` Additive Weighted Linear-Sieve Barrier Under Symmetric Kernel Integrability
(`0 < k₁ * θ ≤ 4`)**. -/
theorem weightedSieveMainTerm_nonpos_le_half_of_kernel_integrable
    {eGamma θ k₁ lam : ℝ} {F f ψ : ℝ → ℝ}
    (hJR : JurkatRichertEnvelope eGamma F f)
    (hAdm : IsPTwoAdmissibleWeight k₁ θ lam ψ)
    (hk₁ : 0 < k₁) (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hlo : 1 / k₁ ≤ θ) (hs4 : k₁ * θ ≤ 4) (hlam : 0 < lam)
    (hInt_base_of_gt : 2 < k₁ * θ →
      IntervalIntegrable (fun u => ψ u * (2 * eGamma / (k₁ * u * (θ - u))))
        volume (1 / k₁) (θ - 1 / k₁))
    (hInt_refl_of_gt : 2 < k₁ * θ →
      IntervalIntegrable (fun u => ψ (θ - u) * (2 * eGamma / (k₁ * u * (θ - u))))
        volume (1 / k₁) (θ - 1 / k₁))
    (hInt_mid : IntervalIntegrable (fun u => ψ u * F (k₁ * (θ - u)) / u) volume
      (1 / k₁) (max (1 / k₁) (θ - 1 / k₁)))
    (hInt_tail : IntervalIntegrable (fun u => ψ u * F (k₁ * (θ - u)) / u) volume
      (max (1 / k₁) (θ - 1 / k₁)) θ) :
    weightedSieveMainTerm eGamma F f θ k₁ lam ψ ≤ 0 := by
  unfold weightedSieveMainTerm
  have he_pos := hJR.eGamma_pos
  have hk_e_pos : 0 < k₁ * eGamma⁻¹ := mul_pos hk₁ (inv_pos.mpr he_pos)
  by_cases hs2 : k₁ * θ ≤ 2
  · have hf0 : f (k₁ * θ) ≤ 0 := hJR.f_le_zero_of_le_two (k₁ * θ) (mul_pos hk₁ hθ_pos) hs2
    have hterm1 : lam * k₁ * eGamma⁻¹ * f (k₁ * θ) ≤ 0 := by
      have : 0 < lam * k₁ * eGamma⁻¹ := mul_pos (mul_pos hlam hk₁) (inv_pos.mpr he_pos)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt this) hf0
    have hint_nn : 0 ≤ ∫ u in (1 / k₁)..θ, ψ u * F (k₁ * (θ - u)) / u := by
      refine intervalIntegral.integral_nonneg hlo fun u hu => ?_
      rw [Set.mem_Icc] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
      by_cases huθ : u = θ
      · subst huθ; simp [hAdm.supp_lt_theta u (le_refl u)]
      · have hθu_pos : 0 < k₁ * (θ - u) := mul_pos hk₁ (by linarith [hu.2, Ne.lt_of_le huθ hu.2])
        have hF_nn : 0 ≤ F (k₁ * (θ - u)) := le_trans zero_le_one (hJR.F_ge_one _ hθu_pos)
        exact div_nonneg (mul_nonneg (hAdm.nonneg u) hF_nn) (le_of_lt hu_pos)
    have hterm2 : 0 ≤ k₁ * eGamma⁻¹ * ∫ u in (1 / k₁)..θ, ψ u * F (k₁ * (θ - u)) / u :=
      mul_nonneg (le_of_lt hk_e_pos) hint_nn
    linarith
  · have hs_gt2 : 2 < k₁ * θ := not_le.mp hs2
    have hab : 1 / k₁ < θ - 1 / k₁ := by
      have h2lt : 2 / k₁ < θ := (div_lt_iff₀ hk₁).mpr (by linarith [show θ * k₁ = k₁ * θ by ring])
      have h2eq : (2 : ℝ) / k₁ = 1 / k₁ + 1 / k₁ := by ring
      linarith
    have hmax_eq : max (1 / k₁) (θ - 1 / k₁) = θ - 1 / k₁ := max_eq_right (le_of_lt hab)
    rw [hmax_eq] at hInt_mid hInt_tail
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hInt_mid hInt_tail).symm
    rw [hsplit]
    have htail_nn : 0 ≤ ∫ u in (θ - 1 / k₁)..θ, ψ u * F (k₁ * (θ - u)) / u := by
      refine intervalIntegral.integral_nonneg (by linarith [div_pos one_pos hk₁]) fun u hu => ?_
      rw [Set.mem_Icc] at hu
      have hu_pos : 0 < u := lt_trans (div_pos one_pos hk₁) (lt_of_lt_of_le hab hu.1)
      by_cases huθ : u = θ
      · subst huθ; simp [hAdm.supp_lt_theta u (le_refl u)]
      · have hθu_pos : 0 < k₁ * (θ - u) := mul_pos hk₁ (by linarith [hu.2, Ne.lt_of_le huθ hu.2])
        have hF_nn : 0 ≤ F (k₁ * (θ - u)) := le_trans zero_le_one (hJR.F_ge_one _ hθu_pos)
        exact div_nonneg (mul_nonneg (hAdm.nonneg u) hF_nn) (le_of_lt hu_pos)
    have hInt_base := hInt_base_of_gt hs_gt2
    have hInt_refl := hInt_refl_of_gt hs_gt2
    have hmono1 : (∫ u in (1 / k₁)..(θ - 1 / k₁), ψ u * (2 * eGamma / (k₁ * u * (θ - u)))) ≤
        ∫ u in (1 / k₁)..(θ - 1 / k₁), ψ u * F (k₁ * (θ - u)) / u := by
      refine intervalIntegral.integral_mono_on (le_of_lt hab) hInt_base hInt_mid fun u hu => ?_
      rw [Set.mem_Icc] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
      have hθu_pos : 0 < θ - u := by linarith [hu.2, div_pos one_pos hk₁]
      have hF_lb : 2 * eGamma / (k₁ * (θ - u)) ≤ F (k₁ * (θ - u)) :=
        hJR.F_ge_inv _ (mul_pos hk₁ hθu_pos)
      calc ψ u * (2 * eGamma / (k₁ * u * (θ - u)))
          = ψ u * (2 * eGamma / (k₁ * (θ - u))) / u := by rw [mul_right_comm k₁ u, ← div_div, ← mul_div_assoc]
        _ ≤ ψ u * F (k₁ * (θ - u)) / u :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF_lb (hAdm.nonneg u))
                (le_of_lt hu_pos)
    have hrefl : (∫ u in (1 / k₁)..(θ - 1 / k₁),
          ψ (θ - u) * (2 * eGamma / (k₁ * u * (θ - u)))) =
        ∫ u in (1 / k₁)..(θ - 1 / k₁), ψ u * (2 * eGamma / (k₁ * u * (θ - u))) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun x => ψ x * (2 * eGamma / (k₁ * x * (θ - x)))) θ (a := 1 / k₁) (b := θ - 1 / k₁)
      have hend1 : θ - (θ - 1 / k₁) = 1 / k₁ := by ring
      rw [hend1] at hcomp
      refine Eq.trans ?_ hcomp
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hden : θ - (θ - u) = u := by ring
      rw [hden]
      ring
    have hcont_inv : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (θ - u)))
        (Set.Icc (1 / k₁) (θ - 1 / k₁)) := by
      refine ContinuousOn.div continuousOn_const
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
      intro u hu
      rw [Set.mem_Icc] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
      have hθu_pos : 0 < θ - u := by linarith [hu.2, div_pos one_pos hk₁]
      exact mul_ne_zero (ne_of_gt hu_pos) (ne_of_gt hθu_pos)
    have hInt_const : IntervalIntegrable
        (fun u => lam * (2 * eGamma / k₁) * (1 / (u * (θ - u))))
        volume (1 / k₁) (θ - 1 / k₁) :=
      (continuousOn_const.mul hcont_inv).intervalIntegrable_of_Icc (le_of_lt hab)
    have hsum_lb : (∫ u in (1 / k₁)..(θ - 1 / k₁),
          lam * (2 * eGamma / k₁) * (1 / (u * (θ - u)))) ≤
        (∫ u in (1 / k₁)..(θ - 1 / k₁), ψ u * (2 * eGamma / (k₁ * u * (θ - u)))) +
        (∫ u in (1 / k₁)..(θ - 1 / k₁), ψ (θ - u) * (2 * eGamma / (k₁ * u * (θ - u)))) := by
      rw [← intervalIntegral.integral_add hInt_base hInt_refl]
      refine intervalIntegral.integral_mono_on (le_of_lt hab) hInt_const
        (hInt_base.add hInt_refl) fun u hu => ?_
      rw [Set.mem_Icc] at hu
      have hu3_ge_θ : θ ≤ 1 - θ := by linarith
      have hu3_ge_inv : 1 / k₁ ≤ 1 - θ := le_trans hlo hu3_ge_θ
      have hcover := hAdm.three_factor_cover u (θ - u) (1 - θ) hu.1 (by linarith [hu.2])
        hu3_ge_inv (by ring)
      rw [hAdm.supp_lt_theta (1 - θ) hu3_ge_θ, add_zero] at hcover
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
      have hθu_pos : 0 < θ - u := by linarith [hu.2, div_pos one_pos hk₁]
      have hker_nn : 0 ≤ 2 * eGamma / (k₁ * u * (θ - u)) := by positivity
      calc lam * (2 * eGamma / k₁) * (1 / (u * (θ - u)))
          = lam * (2 * eGamma / (k₁ * u * (θ - u))) := by rw [mul_assoc, div_mul_div_comm, mul_one, ← mul_assoc k₁]
        _ ≤ (ψ u + ψ (θ - u)) * (2 * eGamma / (k₁ * u * (θ - u))) :=
              mul_le_mul_of_nonneg_right hcover hker_nn
        _ = ψ u * (2 * eGamma / (k₁ * u * (θ - u))) +
              ψ (θ - u) * (2 * eGamma / (k₁ * u * (θ - u))) := by ring
    rw [hrefl] at hsum_lb
    rw [intervalIntegral.integral_const_mul, integral_inv_mul_sub_theta hk₁ hθ_pos hs_gt2] at hsum_lb
    have hmid_lb : lam * (eGamma / k₁) * ((2 / θ) * Real.log (k₁ * θ - 1)) ≤
        ∫ u in (1 / k₁)..(θ - 1 / k₁), ψ u * F (k₁ * (θ - u)) / u := by
      rw [mul_div_assoc 2 eGamma k₁] at hsum_lb
      have hhalf : lam * (eGamma / k₁) * ((2 / θ) * Real.log (k₁ * θ - 1)) ≤
          ∫ u in (1 / k₁)..(θ - 1 / k₁), ψ u * (2 * eGamma / (k₁ * u * (θ - u))) := by
        linarith
      exact le_trans hhalf hmono1
    have hf_ub : f (k₁ * θ) ≤ 2 * eGamma * Real.log (k₁ * θ - 1) / (k₁ * θ) :=
      hJR.f_le_log_of_le_four (k₁ * θ) hs_gt2 hs4
    have hlhs_ub : lam * k₁ * eGamma⁻¹ * f (k₁ * θ) ≤ (2 * lam / θ) * Real.log (k₁ * θ - 1) := by
      have hpos1 : 0 ≤ lam * k₁ * eGamma⁻¹ := by positivity
      calc lam * k₁ * eGamma⁻¹ * f (k₁ * θ)
          ≤ lam * k₁ * eGamma⁻¹ * (2 * eGamma * Real.log (k₁ * θ - 1) / (k₁ * θ)) :=
            mul_le_mul_of_nonneg_left hf_ub hpos1
        _ = (2 * lam / θ) * Real.log (k₁ * θ - 1) := by
            have he_ne : eGamma ≠ 0 := ne_of_gt he_pos
            have hk_ne : k₁ ≠ 0 := ne_of_gt hk₁
            have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
            field_simp
    have hrhs_lb : (2 * lam / θ) * Real.log (k₁ * θ - 1) ≤
        k₁ * eGamma⁻¹ * ((∫ u in (1 / k₁)..(θ - 1 / k₁), ψ u * F (k₁ * (θ - u)) / u) +
          (∫ u in (θ - 1 / k₁)..θ, ψ u * F (k₁ * (θ - u)) / u)) := by
      have h1 : (2 * lam / θ) * Real.log (k₁ * θ - 1) =
          k₁ * eGamma⁻¹ * (lam * (eGamma / k₁) * ((2 / θ) * Real.log (k₁ * θ - 1))) := by
        have he_ne : eGamma ≠ 0 := ne_of_gt he_pos
        have hk_ne : k₁ ≠ 0 := ne_of_gt hk₁
        have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hk_e_pos)
    linarith

/-- **Level-`1/2` Continuous & Subinterval-Integrable Weighted Linear-Sieve Barrier
(`0 < k₁ * θ ≤ 4`)**. -/
theorem weightedSieveMainTerm_nonpos_le_half
    {eGamma θ k₁ lam : ℝ} {F f ψ : ℝ → ℝ}
    (hJR : JurkatRichertEnvelope eGamma F f)
    (hAdm : IsPTwoAdmissibleWeight k₁ θ lam ψ)
    (hk₁ : 0 < k₁) (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hlo : 1 / k₁ ≤ θ) (hs4 : k₁ * θ ≤ 4) (hlam : 0 < lam)
    (hcont_ψ : ContinuousOn ψ (Set.Icc (1 / k₁) θ))
    (hInt_mid : IntervalIntegrable (fun u => ψ u * F (k₁ * (θ - u)) / u) volume
      (1 / k₁) (max (1 / k₁) (θ - 1 / k₁)))
    (hInt_tail : IntervalIntegrable (fun u => ψ u * F (k₁ * (θ - u)) / u) volume
      (max (1 / k₁) (θ - 1 / k₁)) θ) :
    weightedSieveMainTerm eGamma F f θ k₁ lam ψ ≤ 0 := by
  have hker : 2 < k₁ * θ →
      1 / k₁ < θ - 1 / k₁ ∧
      ContinuousOn (fun u : ℝ => 2 * eGamma / (k₁ * u * (θ - u)))
        (Set.Icc (1 / k₁) (θ - 1 / k₁)) := by
    intro hs_gt2
    have hab : 1 / k₁ < θ - 1 / k₁ := by
      have h2lt : 2 / k₁ < θ := (div_lt_iff₀ hk₁).mpr (by linarith [show θ * k₁ = k₁ * θ by ring])
      have h2eq : (2 : ℝ) / k₁ = 1 / k₁ + 1 / k₁ := by ring
      linarith
    refine ⟨hab, ?_⟩
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
    intro u hu
    rw [Set.mem_Icc] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
    have hθu_pos : 0 < θ - u := by linarith [hu.2, div_pos one_pos hk₁]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hk₁) (ne_of_gt hu_pos)) (ne_of_gt hθu_pos)
  refine weightedSieveMainTerm_nonpos_le_half_of_kernel_integrable hJR hAdm hk₁ hθ_pos hθ_half
    hlo hs4 hlam (fun hs => ?_) (fun hs => ?_) hInt_mid hInt_tail
  · rcases hker hs with ⟨hab, hcont_ker⟩
    have hsub_Icc : Set.Icc (1 / k₁) (θ - 1 / k₁) ⊆ Set.Icc (1 / k₁) θ :=
      Set.Icc_subset_Icc_right (by linarith [div_pos one_pos hk₁])
    exact ((hcont_ψ.mono hsub_Icc).mul hcont_ker).intervalIntegrable_of_Icc (le_of_lt hab)
  · rcases hker hs with ⟨hab, hcont_ker⟩
    have hcont_sub : ContinuousOn (fun u : ℝ => ψ (θ - u)) (Set.Icc (1 / k₁) (θ - 1 / k₁)) := by
      refine hcont_ψ.comp (continuousOn_const.sub continuousOn_id) ?_
      intro u hu
      rw [Set.mem_Icc] at hu ⊢
      constructor <;> linarith [div_pos one_pos hk₁]
    exact (hcont_sub.mul hcont_ker).intervalIntegrable_of_Icc (le_of_lt hab)

/-- Scaled Kuhn step weights `kuhnWeight uCut c` (`c ≥ 0`, `1/3 < uCut ≤ θ`) are `P₂`-admissible
with threshold `λ = c`. -/
theorem kuhnWeight_pos_isPTwoAdmissible {k₁ θ uCut c : ℝ}
    (hc : 0 ≤ c) (hCut_hi : uCut ≤ θ) (hCut_lo : (1 : ℝ) / 3 < uCut) :
    IsPTwoAdmissibleWeight k₁ θ c (kuhnWeight uCut c) where
  nonneg u := by
    unfold kuhnWeight
    split_ifs
    · exact hc
    · norm_num
  supp_lt_theta u hu := by
    unfold kuhnWeight
    have : ¬ u < uCut := not_lt.mpr (le_trans hCut_hi hu)
    simp [this]
  three_factor_cover u₁ u₂ u₃ _ _ _ hsum := by
    unfold kuhnWeight
    by_cases h1 : u₁ < uCut
    · have h2 : 0 ≤ (if u₂ < uCut then c else 0) := by
        split_ifs
        · exact hc
        · norm_num
      have h3 : 0 ≤ (if u₃ < uCut then c else 0) := by
        split_ifs
        · exact hc
        · norm_num
      simp [h1]; linarith
    · by_cases h2 : u₂ < uCut
      · have h3 : 0 ≤ (if u₃ < uCut then c else 0) := by
          split_ifs
          · exact hc
          · norm_num
        simp [h1, h2]; linarith
      · have h3 : u₃ < uCut := by linarith
        simp [h1, h2, h3]

/-- Multiplying a continuous kernel on `[a, b]` by `kuhnWeight uCut c` preserves interval
integrability despite the jump discontinuity at `uCut`. -/
theorem intervalIntegrable_kuhnWeight_mul_continuousOn
    {a b uCut c : ℝ} {K : ℝ → ℝ} (hab : a ≤ b) (hK : ContinuousOn K (Set.Icc a b)) :
    IntervalIntegrable (fun u => kuhnWeight uCut c u * K u) volume a b := by
  set m : ℝ := min b (max a uCut)
  have ham : a ≤ m := le_min hab (le_max_left a uCut)
  have hmb : m ≤ b := min_le_left b (max a uCut)
  have hleft : IntervalIntegrable (fun u => kuhnWeight uCut c u * K u) volume a m := by
    have hcK : IntervalIntegrable (fun u => c * K u) volume a m :=
      (continuousOn_const.mul (hK.mono (Set.Icc_subset_Icc_right hmb))).intervalIntegrable_of_Icc ham
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ham] at hcK ⊢
    refine hcK.congr_fun ?_ measurableSet_Ioo
    intro u hu
    rw [Set.mem_Ioo] at hu
    have ha_lt_max : a < max a uCut :=
      lt_of_lt_of_le (lt_trans hu.1 hu.2) (min_le_right b (max a uCut))
    have ha_lt_cut : a < uCut := by
      by_contra hnot
      rw [max_eq_left (not_lt.mp hnot)] at ha_lt_max
      exact lt_irrefl a ha_lt_max
    have hu_lt_cut : u < uCut := by
      have hm_le_cut : m ≤ uCut :=
        le_trans (min_le_right b (max a uCut)) (le_of_eq (max_eq_right (le_of_lt ha_lt_cut)))
      exact lt_of_lt_of_le hu.2 hm_le_cut
    simp [kuhnWeight, hu_lt_cut]
  have hright : IntervalIntegrable (fun u => kuhnWeight uCut c u * K u) volume m b := by
    have hz : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume m b := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hmb] at hz ⊢
    refine hz.congr_fun ?_ measurableSet_Ioo
    intro u hu
    rw [Set.mem_Ioo] at hu
    have hm_lt_b : min b (max a uCut) < b := lt_trans hu.1 hu.2
    have hmax_lt_b : max a uCut < b := by
      by_contra hnot
      rw [min_eq_left (not_lt.mp hnot)] at hm_lt_b
      exact lt_irrefl b hm_lt_b
    have hnot_lt : ¬ u < uCut := by
      have hcut_le_m : uCut ≤ m := by
        dsimp only [m]
        rw [min_eq_right (le_of_lt hmax_lt_b)]
        exact le_max_right a uCut
      exact not_lt.mpr (le_trans hcut_le_m (le_of_lt hu.1))
    simp [kuhnWeight, hnot_lt]
  exact hleft.trans hright

/-- Multiplying a continuous kernel on `[a, b]` by the reflected step weight
`u ↦ kuhnWeight uCut c (θ - u)` preserves interval integrability despite the jump at `θ - uCut`. -/
theorem intervalIntegrable_kuhnWeight_sub_mul_continuousOn
    {a b θ uCut c : ℝ} {K : ℝ → ℝ} (hab : a ≤ b) (hK : ContinuousOn K (Set.Icc a b)) :
    IntervalIntegrable (fun u => kuhnWeight uCut c (θ - u) * K u) volume a b := by
  set m : ℝ := min b (max a (θ - uCut))
  have ham : a ≤ m := le_min hab (le_max_left a (θ - uCut))
  have hmb : m ≤ b := min_le_left b (max a (θ - uCut))
  have hleft : IntervalIntegrable (fun u => kuhnWeight uCut c (θ - u) * K u) volume a m := by
    have hz : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a m := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ham] at hz ⊢
    refine hz.congr_fun ?_ measurableSet_Ioo
    intro u hu
    rw [Set.mem_Ioo] at hu
    have ha_lt_max : a < max a (θ - uCut) :=
      lt_of_lt_of_le (lt_trans hu.1 hu.2) (min_le_right b (max a (θ - uCut)))
    have ha_lt_sub : a < θ - uCut := by
      by_contra hnot
      rw [max_eq_left (not_lt.mp hnot)] at ha_lt_max
      exact lt_irrefl a ha_lt_max
    have hu_lt_sub : u < θ - uCut := by
      have hm_le_sub : m ≤ θ - uCut :=
        le_trans (min_le_right b (max a (θ - uCut)))
          (le_of_eq (max_eq_right (le_of_lt ha_lt_sub)))
      exact lt_of_lt_of_le hu.2 hm_le_sub
    have hnot_lt : ¬ θ - u < uCut := by linarith
    simp [kuhnWeight, hnot_lt]
  have hright : IntervalIntegrable (fun u => kuhnWeight uCut c (θ - u) * K u) volume m b := by
    have hcK : IntervalIntegrable (fun u => c * K u) volume m b :=
      (continuousOn_const.mul (hK.mono (Set.Icc_subset_Icc_left ham))).intervalIntegrable_of_Icc hmb
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hmb] at hcK ⊢
    refine hcK.congr_fun ?_ measurableSet_Ioo
    intro u hu
    rw [Set.mem_Ioo] at hu
    have hm_lt_b : min b (max a (θ - uCut)) < b := lt_trans hu.1 hu.2
    have hmax_lt_b : max a (θ - uCut) < b := by
      by_contra hnot
      rw [min_eq_left (not_lt.mp hnot)] at hm_lt_b
      exact lt_irrefl b hm_lt_b
    have hlt_cut : θ - u < uCut := by
      have hsub_le_m : θ - uCut ≤ m := by
        dsimp only [m]
        rw [min_eq_right (le_of_lt hmax_lt_b)]
        exact le_max_right a (θ - uCut)
      linarith [hu.1]
    simp [kuhnWeight, hlt_cut]
  exact hleft.trans hright

/-- **Level-`1/2` Jump-Permitting Kuhn Step-Weight Linear-Sieve Barrier (`0 < k₁ * θ ≤ 4`)**:
Permitting the jump discontinuity of `kuhnWeight uCut c` at `u = uCut`, every subinterval-integrable
`P₂`-admissible Kuhn step weight (`0 < c`, `1 / 3 < uCut ≤ θ ≤ 1 / 2`) has nonpositive Jurkat–Richert
linear-sieve main term across `0 < k₁ * θ ≤ 4`. -/
theorem kuhn_weightedSieveMainTerm_nonpos_le_half
    {eGamma θ k₁ uCut c : ℝ} {F f : ℝ → ℝ}
    (hJR : JurkatRichertEnvelope eGamma F f)
    (hk₁ : 0 < k₁) (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hlo : 1 / k₁ ≤ θ) (hs4 : k₁ * θ ≤ 4) (hc : 0 < c)
    (hCut_lo : (1 : ℝ) / 3 < uCut) (hCut_hi : uCut ≤ θ)
    (hInt_mid : IntervalIntegrable
      (fun u => kuhnWeight uCut c u * F (k₁ * (θ - u)) / u) volume
      (1 / k₁) (max (1 / k₁) (θ - 1 / k₁)))
    (hInt_tail : IntervalIntegrable
      (fun u => kuhnWeight uCut c u * F (k₁ * (θ - u)) / u) volume
      (max (1 / k₁) (θ - 1 / k₁)) θ) :
    weightedSieveMainTerm eGamma F f θ k₁ c (kuhnWeight uCut c) ≤ 0 := by
  have hAdm := kuhnWeight_pos_isPTwoAdmissible (k₁ := k₁) (le_of_lt hc) hCut_hi hCut_lo
  have hker : 2 < k₁ * θ →
      1 / k₁ < θ - 1 / k₁ ∧
      ContinuousOn (fun u : ℝ => 2 * eGamma / (k₁ * u * (θ - u)))
        (Set.Icc (1 / k₁) (θ - 1 / k₁)) := by
    intro hs_gt2
    have hab : 1 / k₁ < θ - 1 / k₁ := by
      have h2lt : 2 / k₁ < θ := (div_lt_iff₀ hk₁).mpr (by linarith [show θ * k₁ = k₁ * θ by ring])
      have h2eq : (2 : ℝ) / k₁ = 1 / k₁ + 1 / k₁ := by ring
      linarith
    refine ⟨hab, ?_⟩
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
    intro u hu
    rw [Set.mem_Icc] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
    have hθu_pos : 0 < θ - u := by linarith [hu.2, div_pos one_pos hk₁]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hk₁) (ne_of_gt hu_pos)) (ne_of_gt hθu_pos)
  refine weightedSieveMainTerm_nonpos_le_half_of_kernel_integrable hJR hAdm hk₁ hθ_pos hθ_half
    hlo hs4 hc (fun hs => ?_) (fun hs => ?_) hInt_mid hInt_tail
  · rcases hker hs with ⟨hab, hcont_ker⟩
    exact intervalIntegrable_kuhnWeight_mul_continuousOn (le_of_lt hab) hcont_ker
  · rcases hker hs with ⟨hab, hcont_ker⟩
    exact intervalIntegrable_kuhnWeight_sub_mul_continuousOn (le_of_lt hab) hcont_ker

/-- Whenever the Kuhn cutoff `uCut` lies strictly below `θ` (`uCut < θ`) and `F` is continuous on
`(0, ∞)`, `kuhnWeight uCut c u * F (k₁ * (θ - u)) / u` vanishes near `u = θ` and is automatically
`IntervalIntegrable` on every subinterval `[a, b] ⊆ [1 / k₁, θ]`. -/
theorem intervalIntegrable_kuhnWeight_sieve_of_lt_theta
    {θ k₁ uCut c a b : ℝ} {F : ℝ → ℝ}
    (hk₁ : 0 < k₁) (hCut_lt : uCut < θ) (hF : ContinuousOn F (Set.Ioi 0))
    (ha : 1 / k₁ ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => kuhnWeight uCut c u * F (k₁ * (θ - u)) / u) volume a b := by
  set m : ℝ := min b (max a uCut)
  have ham : a ≤ m := le_min hab (le_max_left a uCut)
  have hmb : m ≤ b := min_le_left b (max a uCut)
  have hleft :
      IntervalIntegrable (fun u => kuhnWeight uCut c u * F (k₁ * (θ - u)) / u) volume a m := by
    by_cases ha_eq : a = m
    · rw [ha_eq]
    · have ham_lt : a < m := lt_of_le_of_ne ham ha_eq
      have ha_lt_max : a < max a uCut := lt_of_lt_of_le ham_lt (min_le_right b (max a uCut))
      have ha_lt_cut : a < uCut := by
        by_contra hnot
        rw [max_eq_left (not_lt.mp hnot)] at ha_lt_max
        exact lt_irrefl a ha_lt_max
      have hm_le_cut : m ≤ uCut :=
        le_trans (min_le_right b (max a uCut)) (le_of_eq (max_eq_right (le_of_lt ha_lt_cut)))
      have hcont_active : ContinuousOn (fun u : ℝ => c * F (k₁ * (θ - u)) / u) (Set.Icc a m) := by
        have hF_comp : ContinuousOn (fun u : ℝ => F (k₁ * (θ - u))) (Set.Icc a m) := by
          refine hF.comp (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_
          intro u hu
          rw [Set.mem_Icc] at hu
          rw [Set.mem_Ioi]
          exact mul_pos hk₁ (by linarith [hu.2])
        refine (continuousOn_const.mul hF_comp).div continuousOn_id ?_
        intro u hu
        rw [Set.mem_Icc] at hu
        exact ne_of_gt (lt_of_lt_of_le (div_pos one_pos hk₁) (le_trans ha hu.1))
      have hcInt : IntervalIntegrable (fun u => c * F (k₁ * (θ - u)) / u) volume a m :=
        hcont_active.intervalIntegrable_of_Icc ham
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ham] at hcInt ⊢
      refine hcInt.congr_fun ?_ measurableSet_Ioo
      intro u hu
      rw [Set.mem_Ioo] at hu
      have hu_lt_cut : u < uCut := lt_of_lt_of_le hu.2 hm_le_cut
      simp [kuhnWeight, hu_lt_cut]
  have hright :
      IntervalIntegrable (fun u => kuhnWeight uCut c u * F (k₁ * (θ - u)) / u) volume m b := by
    have hz : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume m b := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hmb] at hz ⊢
    refine hz.congr_fun ?_ measurableSet_Ioo
    intro u hu
    rw [Set.mem_Ioo] at hu
    have hm_lt_b : min b (max a uCut) < b := lt_trans hu.1 hu.2
    have hmax_lt_b : max a uCut < b := by
      by_contra hnot
      rw [min_eq_left (not_lt.mp hnot)] at hm_lt_b
      exact lt_irrefl b hm_lt_b
    have hnot_lt : ¬ u < uCut := by
      have hcut_le_m : uCut ≤ m := by
        dsimp only [m]
        rw [min_eq_right (le_of_lt hmax_lt_b)]
        exact le_max_right a uCut
      exact not_lt.mpr (le_trans hcut_le_m (le_of_lt hu.1))
    simp [kuhnWeight, hnot_lt]
  exact hleft.trans hright

/-- **Unconditional Level-`1/2` Barrier for Interior Kuhn Cutoffs (`1 / 3 < uCut < θ ≤ 1 / 2`)**:
Whenever `F` is continuous on `(0, ∞)` and the Kuhn step cutoff lies strictly inside `[1 / k₁, θ)`
(`1 / 3 < uCut < θ`), `kuhnWeight uCut c u * F (k₁ * (θ - u)) / u` is automatically integrable on
`(1 / k₁)..θ` despite the jump at `uCut`, and the Jurkat–Richert linear-sieve main term is `≤ 0`
throughout `0 < k₁ * θ ≤ 4` with zero external continuity or integrability assumptions on `ψ`. -/
theorem kuhn_interior_weightedSieveMainTerm_nonpos_le_half
    {eGamma θ k₁ uCut c : ℝ} {F f : ℝ → ℝ}
    (hJR : JurkatRichertEnvelope eGamma F f)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hk₁ : 0 < k₁) (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hlo : 1 / k₁ ≤ θ) (hs4 : k₁ * θ ≤ 4) (hc : 0 < c)
    (hCut_lo : (1 : ℝ) / 3 < uCut) (hCut_lt : uCut < θ) :
    IntervalIntegrable (fun u => kuhnWeight uCut c u * F (k₁ * (θ - u)) / u)
      volume (1 / k₁) θ ∧
    weightedSieveMainTerm eGamma F f θ k₁ c (kuhnWeight uCut c) ≤ 0 := by
  have hmid_le_θ : max (1 / k₁) (θ - 1 / k₁) ≤ θ :=
    max_le hlo (by linarith [div_pos one_pos hk₁])
  have hInt_mid := intervalIntegrable_kuhnWeight_sieve_of_lt_theta (c := c) hk₁ hCut_lt hF_cont
    (le_refl (1 / k₁)) (le_max_left (1 / k₁) (θ - 1 / k₁))
  have hInt_tail := intervalIntegrable_kuhnWeight_sieve_of_lt_theta (c := c) hk₁ hCut_lt hF_cont
    (le_max_left (1 / k₁) (θ - 1 / k₁)) hmid_le_θ
  exact ⟨hInt_mid.trans hInt_tail,
    kuhn_weightedSieveMainTerm_nonpos_le_half hJR hk₁ hθ_pos hθ_half hlo hs4 hc hCut_lo
      (le_of_lt hCut_lt) hInt_mid hInt_tail⟩

theorem continuousOn_jrUpperExplicit (eGamma : ℝ) :
    ContinuousOn (jrUpperExplicit eGamma) (Set.Ioi 0) :=
  ContinuousOn.sup continuousOn_const (continuousOn_const.div continuousOn_id (fun _ hx => ne_of_gt hx))

/-- **Unconditional Explicit Jurkat–Richert Barrier for Interior Kuhn Cutoffs**:
For `(jrUpperExplicit eGamma, jrLowerExplicit eGamma)` (`0 < eGamma`) and every interior Kuhn step
weight `kuhnWeight uCut 1` with `1 / 3 < uCut < θ ≤ 1 / 2` (for instance `θ = 1 / 2`, `k₁ = 6`,
`uCut = 2 / 5`), the sieve integrand is integrable on `(1 / k₁)..θ` and the linear-sieve main term
is `≤ 0` across `0 < k₁ * θ ≤ 4`. -/
theorem kuhn_interior_explicit_weightedSieveMainTerm_nonpos_le_half
    {eGamma θ k₁ uCut : ℝ}
    (he : 0 < eGamma) (hk₁ : 0 < k₁) (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hlo : 1 / k₁ ≤ θ) (hs4 : k₁ * θ ≤ 4)
    (hCut_lo : (1 : ℝ) / 3 < uCut) (hCut_lt : uCut < θ) :
    IntervalIntegrable
      (fun u => kuhnWeight uCut 1 u * jrUpperExplicit eGamma (k₁ * (θ - u)) / u)
      volume (1 / k₁) θ ∧
    weightedSieveMainTerm eGamma (jrUpperExplicit eGamma) (jrLowerExplicit eGamma)
      θ k₁ 1 (kuhnWeight uCut 1) ≤ 0 :=
  kuhn_interior_weightedSieveMainTerm_nonpos_le_half (jrExplicit_satisfies_envelope he)
    (continuousOn_jrUpperExplicit eGamma) hk₁ hθ_pos hθ_half hlo hs4 one_pos hCut_lo hCut_lt

/-- **Strict Negativity for Richert's Logarithmic Sieve (`0 < k₁ * θ ≤ 4`, `θ ≤ 1/2`)**. -/
theorem richert_weightedSieveMainTerm_lt_zero
    {eGamma θ k₁ k₂ : ℝ} {F f : ℝ → ℝ}
    (hJR : JurkatRichertEnvelope eGamma F f)
    (hk₁ : 0 < k₁) (hk₂_pos : 0 < k₂) (hk₂_lt3 : k₂ < 3)
    (h12 : 1 / k₁ < 1 / k₂) (hsupp : 1 / k₂ ≤ θ) (hθ_half : θ ≤ 1 / 2)
    (hs4 : k₁ * θ ≤ 4)
    (hInt_k2 : IntervalIntegrable
      (fun u => richertWeight k₂ u * F (k₁ * (θ - u)) / u) volume (1 / k₁) (1 / k₂))
    (hInt_k2_rest : IntervalIntegrable
      (fun u => richertWeight k₂ u * F (k₁ * (θ - u)) / u) volume (1 / k₂) θ)
    (hInt_mid : IntervalIntegrable
      (fun u => richertWeight k₂ u * F (k₁ * (θ - u)) / u) volume
      (1 / k₁) (max (1 / k₁) (θ - 1 / k₁)))
    (hInt_tail : IntervalIntegrable
      (fun u => richertWeight k₂ u * F (k₁ * (θ - u)) / u) volume
      (max (1 / k₁) (θ - 1 / k₁)) θ) :
    weightedSieveMainTerm eGamma F f θ k₁ (3 - k₂) (richertWeight k₂) < 0 := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (lt_trans (div_pos one_pos hk₁) h12) hsupp
  have he_pos := hJR.eGamma_pos
  have hk_e_pos : 0 < k₁ * eGamma⁻¹ := mul_pos hk₁ (inv_pos.mpr he_pos)
  have hAdm := richertWeight_isPTwoAdmissible (k₁ := k₁) hk₂_pos hsupp
  by_cases hs2 : k₁ * θ ≤ 2
  · unfold weightedSieveMainTerm
    have hf0 : f (k₁ * θ) ≤ 0 := hJR.f_le_zero_of_le_two _ (mul_pos hk₁ hθ_pos) hs2
    have hterm1 : (3 - k₂) * k₁ * eGamma⁻¹ * f (k₁ * θ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hf0
    set mid := ((1 / k₁) + (1 / k₂)) / 2
    have hlo_mid : 1 / k₁ < mid := by dsimp only [mid]; linarith
    have hmid_hi : mid < 1 / k₂ := by dsimp only [mid]; linarith
    have hc_pos : 0 < (1 - k₂ * mid) / (1 / k₂) := by
      have h1 : k₂ * mid < 1 := by
        have := mul_lt_mul_of_pos_left hmid_hi hk₂_pos
        rwa [mul_one_div_cancel (ne_of_gt hk₂_pos)] at this
      exact div_pos (by linarith) (div_pos one_pos hk₂_pos)
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hInt_k2 hInt_k2_rest).symm
    have hrest_nn : 0 ≤ ∫ u in (1 / k₂)..θ, richertWeight k₂ u * F (k₁ * (θ - u)) / u := by
      refine intervalIntegral.integral_nonneg hsupp fun u hu => ?_
      rw [Set.mem_Icc] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₂_pos) hu.1
      by_cases huθ : u = θ
      · subst huθ; simp [hAdm.supp_lt_theta u (le_refl u)]
      · have hθu_pos : 0 < k₁ * (θ - u) := mul_pos hk₁ (by linarith [hu.2, Ne.lt_of_le huθ hu.2])
        exact div_nonneg (mul_nonneg (hAdm.nonneg u)
          (le_trans zero_le_one (hJR.F_ge_one _ hθu_pos))) (le_of_lt hu_pos)
    have hstep_cont : ContinuousOn (fun u : ℝ => richertWeight k₂ u / (1 / k₂))
        (Set.Icc (1 / k₁) (1 / k₂)) :=
      ((continuous_richertWeight k₂).continuousOn).div continuousOn_const
        (fun _ _ => ne_of_gt (div_pos one_pos hk₂_pos))
    have hmono_k2 : (∫ u in (1 / k₁)..(1 / k₂), richertWeight k₂ u / (1 / k₂)) ≤
        ∫ u in (1 / k₁)..(1 / k₂), richertWeight k₂ u * F (k₁ * (θ - u)) / u := by
      refine intervalIntegral.integral_mono_on (le_of_lt h12)
        (hstep_cont.intervalIntegrable_of_Icc (le_of_lt h12)) hInt_k2 fun u hu => ?_
      rw [Set.mem_Icc] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
      by_cases huθ : u = θ
      · have h1 : u = 1 / k₂ := le_antisymm hu.2 (huθ ▸ hsupp)
        have hzero : richertWeight k₂ u = 0 := by
          unfold richertWeight; rw [h1, mul_one_div_cancel (ne_of_gt hk₂_pos)]; simp
        simp [hzero]
      · have hθ_gt : u < θ := lt_of_le_of_ne (le_trans hu.2 hsupp) huθ
        have hF1 : 1 ≤ F (k₁ * (θ - u)) := hJR.F_ge_one _ (mul_pos hk₁ (by linarith))
        calc richertWeight k₂ u / (1 / k₂)
            ≤ richertWeight k₂ u / u :=
              div_le_div_of_nonneg_left (hAdm.nonneg u) hu_pos hu.2
          _ = richertWeight k₂ u * 1 / u := by ring
          _ ≤ richertWeight k₂ u * F (k₁ * (θ - u)) / u :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF1 (hAdm.nonneg u))
                (le_of_lt hu_pos)
    have hpos_int : 0 < ∫ u in (1 / k₁)..(1 / k₂), richertWeight k₂ u / (1 / k₂) := by
      have h1 : IntervalIntegrable (fun u : ℝ => richertWeight k₂ u / (1 / k₂)) volume (1 / k₁) mid :=
        (hstep_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hmid_hi))).intervalIntegrable_of_Icc
          (le_of_lt hlo_mid)
      have h2 : IntervalIntegrable (fun u : ℝ => richertWeight k₂ u / (1 / k₂)) volume mid (1 / k₂) :=
        (hstep_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hlo_mid))).intervalIntegrable_of_Icc
          (le_of_lt hmid_hi)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hright_nn : 0 ≤ ∫ u in mid..(1 / k₂), richertWeight k₂ u / (1 / k₂) :=
        intervalIntegral.integral_nonneg (le_of_lt hmid_hi) fun u _ =>
          div_nonneg (hAdm.nonneg u) (le_of_lt (div_pos one_pos hk₂_pos))
      have hleft_lb : (∫ u in (1 / k₁)..mid, (1 - k₂ * mid) / (1 / k₂)) ≤
          ∫ u in (1 / k₁)..mid, richertWeight k₂ u / (1 / k₂) := by
        refine intervalIntegral.integral_mono_on (le_of_lt hlo_mid)
          intervalIntegrable_const h1 fun u hu => ?_
        rw [Set.mem_Icc] at hu
        have hrw : 1 - k₂ * mid ≤ richertWeight k₂ u :=
          le_trans (by nlinarith [hu.2]) (le_max_right 0 (1 - k₂ * u))
        exact div_le_div_of_nonneg_right hrw (le_of_lt (div_pos one_pos hk₂_pos))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hleft_lb
      have : 0 < (mid - 1 / k₁) * ((1 - k₂ * mid) / (1 / k₂)) :=
        mul_pos (by linarith) hc_pos
      linarith
    have htot_pos : 0 < k₁ * eGamma⁻¹ *
        ∫ u in (1 / k₁)..θ, richertWeight k₂ u * F (k₁ * (θ - u)) / u := by
      rw [hsplit1]
      exact mul_pos hk_e_pos (by linarith)
    linarith
  · have hs_gt2 : 2 < k₁ * θ := not_le.mp hs2
    have hab : 1 / k₁ < θ - 1 / k₁ := by
      have h2lt : 2 / k₁ < θ := (div_lt_iff₀ hk₁).mpr (by linarith [show θ * k₁ = k₁ * θ by ring])
      have h2eq : (2 : ℝ) / k₁ = 1 / k₁ + 1 / k₁ := by ring
      linarith
    have hk₂_ge2 : 2 ≤ k₂ := by
      have h1 : 1 / k₂ ≤ 1 / 2 := le_trans hsupp hθ_half
      have h2 := (div_le_div_iff₀ hk₂_pos (by norm_num : (0 : ℝ) < 2)).mp h1
      linarith
    by_cases hk₂_gt2 : 2 < k₂
    · set lam' : ℝ := 2 - k₂ * θ
      have hlam'_gt : 3 - k₂ < lam' := by dsimp only [lam']; nlinarith
      unfold weightedSieveMainTerm
      have hmax_eq : max (1 / k₁) (θ - 1 / k₁) = θ - 1 / k₁ := max_eq_right (le_of_lt hab)
      rw [hmax_eq] at hInt_mid hInt_tail
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hInt_mid hInt_tail).symm
      rw [hsplit]
      have htail_nn : 0 ≤ ∫ u in (θ - 1 / k₁)..θ, richertWeight k₂ u * F (k₁ * (θ - u)) / u := by
        refine intervalIntegral.integral_nonneg (by linarith [div_pos one_pos hk₁]) fun u hu => ?_
        rw [Set.mem_Icc] at hu
        have hu_pos : 0 < u := lt_trans (div_pos one_pos hk₁) (lt_of_lt_of_le hab hu.1)
        by_cases huθ : u = θ
        · subst huθ; simp [hAdm.supp_lt_theta u (le_refl u)]
        · have hθu_pos : 0 < k₁ * (θ - u) := mul_pos hk₁ (by linarith [hu.2, Ne.lt_of_le huθ hu.2])
          exact div_nonneg (mul_nonneg (hAdm.nonneg u)
            (le_trans zero_le_one (hJR.F_ge_one _ hθu_pos))) (le_of_lt hu_pos)
      have hcont_ker : ContinuousOn (fun u : ℝ => 2 * eGamma / (k₁ * u * (θ - u)))
          (Set.Icc (1 / k₁) (θ - 1 / k₁)) := by
        refine ContinuousOn.div continuousOn_const
          ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
        intro u hu
        rw [Set.mem_Icc] at hu
        exact mul_ne_zero (mul_ne_zero (ne_of_gt hk₁)
          (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hk₁) hu.1)))
          (ne_of_gt (by linarith [hu.2, div_pos one_pos hk₁]))
      have hInt_base : IntervalIntegrable
          (fun u => richertWeight k₂ u * (2 * eGamma / (k₁ * u * (θ - u))))
          volume (1 / k₁) (θ - 1 / k₁) :=
        (((continuous_richertWeight k₂).continuousOn).mul hcont_ker).intervalIntegrable_of_Icc
          (le_of_lt hab)
      have hInt_refl : IntervalIntegrable
          (fun u => richertWeight k₂ (θ - u) * (2 * eGamma / (k₁ * u * (θ - u))))
          volume (1 / k₁) (θ - 1 / k₁) :=
        ((((continuous_richertWeight k₂).comp (continuous_const.sub continuous_id)).continuousOn).mul
          hcont_ker).intervalIntegrable_of_Icc (le_of_lt hab)
      have hmono1 : (∫ u in (1 / k₁)..(θ - 1 / k₁),
            richertWeight k₂ u * (2 * eGamma / (k₁ * u * (θ - u)))) ≤
          ∫ u in (1 / k₁)..(θ - 1 / k₁), richertWeight k₂ u * F (k₁ * (θ - u)) / u := by
        refine intervalIntegral.integral_mono_on (le_of_lt hab) hInt_base hInt_mid fun u hu => ?_
        rw [Set.mem_Icc] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
        have hθu_pos : 0 < θ - u := by linarith [hu.2, div_pos one_pos hk₁]
        calc richertWeight k₂ u * (2 * eGamma / (k₁ * u * (θ - u)))
            = richertWeight k₂ u * (2 * eGamma / (k₁ * (θ - u))) / u := by rw [mul_right_comm k₁ u, ← div_div, ← mul_div_assoc]
          _ ≤ richertWeight k₂ u * F (k₁ * (θ - u)) / u :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hJR.F_ge_inv _ (mul_pos hk₁ hθu_pos)) (hAdm.nonneg u))
                  (le_of_lt hu_pos)
      have hrefl : (∫ u in (1 / k₁)..(θ - 1 / k₁),
            richertWeight k₂ (θ - u) * (2 * eGamma / (k₁ * u * (θ - u)))) =
          ∫ u in (1 / k₁)..(θ - 1 / k₁),
            richertWeight k₂ u * (2 * eGamma / (k₁ * u * (θ - u))) := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun x => richertWeight k₂ x * (2 * eGamma / (k₁ * x * (θ - x))))
          θ (a := 1 / k₁) (b := θ - 1 / k₁)
        have hend1 : θ - (θ - 1 / k₁) = 1 / k₁ := by ring
        rw [hend1] at hcomp
        refine Eq.trans ?_ hcomp
        refine intervalIntegral.integral_congr fun u _ => ?_
        have hden : θ - (θ - u) = u := by ring
        rw [hden]; ring
      have hcont_inv : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (θ - u)))
          (Set.Icc (1 / k₁) (θ - 1 / k₁)) := by
        refine ContinuousOn.div continuousOn_const
          (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
        intro u hu
        rw [Set.mem_Icc] at hu
        exact mul_ne_zero (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hk₁) hu.1))
          (ne_of_gt (by linarith [hu.2, div_pos one_pos hk₁]))
      have hsum_lb : (∫ u in (1 / k₁)..(θ - 1 / k₁),
            lam' * (2 * eGamma / k₁) * (1 / (u * (θ - u)))) ≤
          (∫ u in (1 / k₁)..(θ - 1 / k₁),
            richertWeight k₂ u * (2 * eGamma / (k₁ * u * (θ - u)))) +
          (∫ u in (1 / k₁)..(θ - 1 / k₁),
            richertWeight k₂ (θ - u) * (2 * eGamma / (k₁ * u * (θ - u)))) := by
        rw [← intervalIntegral.integral_add hInt_base hInt_refl]
        refine intervalIntegral.integral_mono_on (le_of_lt hab)
          ((continuousOn_const.mul hcont_inv).intervalIntegrable_of_Icc (le_of_lt hab))
          (hInt_base.add hInt_refl) fun u hu => ?_
        rw [Set.mem_Icc] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
        have hθu_pos : 0 < θ - u := by linarith [hu.2, div_pos one_pos hk₁]
        have h1 : 1 - k₂ * u ≤ richertWeight k₂ u := le_max_right 0 _
        have h2 : 1 - k₂ * (θ - u) ≤ richertWeight k₂ (θ - u) := le_max_right 0 _
        have hcov : lam' ≤ richertWeight k₂ u + richertWeight k₂ (θ - u) := by
          dsimp only [lam']; linarith
        have hker_nn : 0 ≤ 2 * eGamma / (k₁ * u * (θ - u)) := by positivity
        calc lam' * (2 * eGamma / k₁) * (1 / (u * (θ - u)))
            = lam' * (2 * eGamma / (k₁ * u * (θ - u))) := by rw [mul_assoc, div_mul_div_comm, mul_one, ← mul_assoc k₁]
          _ ≤ (richertWeight k₂ u + richertWeight k₂ (θ - u)) *
                (2 * eGamma / (k₁ * u * (θ - u))) := mul_le_mul_of_nonneg_right hcov hker_nn
          _ = richertWeight k₂ u * (2 * eGamma / (k₁ * u * (θ - u))) +
                richertWeight k₂ (θ - u) * (2 * eGamma / (k₁ * u * (θ - u))) := by ring
      rw [hrefl, intervalIntegral.integral_const_mul,
        integral_inv_mul_sub_theta hk₁ hθ_pos hs_gt2] at hsum_lb
      have hlog_pos : 0 < Real.log (k₁ * θ - 1) := Real.log_pos (by linarith)
      have hmid_lb : lam' * (eGamma / k₁) * ((2 / θ) * Real.log (k₁ * θ - 1)) ≤
          ∫ u in (1 / k₁)..(θ - 1 / k₁), richertWeight k₂ u * F (k₁ * (θ - u)) / u := by
        rw [mul_div_assoc 2 eGamma k₁] at hsum_lb
        exact le_trans (by linarith) hmono1
      have hf_ub := hJR.f_le_log_of_le_four (k₁ * θ) hs_gt2 hs4
      have hlhs_ub : (3 - k₂) * k₁ * eGamma⁻¹ * f (k₁ * θ) ≤
          (2 * (3 - k₂) / θ) * Real.log (k₁ * θ - 1) := by
        calc (3 - k₂) * k₁ * eGamma⁻¹ * f (k₁ * θ)
            ≤ (3 - k₂) * k₁ * eGamma⁻¹ * (2 * eGamma * Real.log (k₁ * θ - 1) / (k₁ * θ)) :=
              mul_le_mul_of_nonneg_left hf_ub (by positivity)
          _ = (2 * (3 - k₂) / θ) * Real.log (k₁ * θ - 1) := by
              have he_ne := ne_of_gt he_pos
              have hk_ne := ne_of_gt hk₁
              have hθ_ne := ne_of_gt hθ_pos
              field_simp
      have hrhs_gt : (2 * (3 - k₂) / θ) * Real.log (k₁ * θ - 1) <
          k₁ * eGamma⁻¹ * ((∫ u in (1 / k₁)..(θ - 1 / k₁),
            richertWeight k₂ u * F (k₁ * (θ - u)) / u) +
            (∫ u in (θ - 1 / k₁)..θ, richertWeight k₂ u * F (k₁ * (θ - u)) / u)) := by
        have h1 : k₁ * eGamma⁻¹ * (lam' * (eGamma / k₁) * ((2 / θ) * Real.log (k₁ * θ - 1))) =
            (2 * lam' / θ) * Real.log (k₁ * θ - 1) := by
          have he_ne := ne_of_gt he_pos
          have hk_ne := ne_of_gt hk₁
          have hθ_ne := ne_of_gt hθ_pos
          field_simp
        have hstrict : (2 * (3 - k₂) / θ) * Real.log (k₁ * θ - 1) <
            (2 * lam' / θ) * Real.log (k₁ * θ - 1) := by
          refine mul_lt_mul_of_pos_right ?_ hlog_pos
          exact div_lt_div_of_pos_right (by linarith) hθ_pos
        have hle_rhs : (2 * lam' / θ) * Real.log (k₁ * θ - 1) ≤
            k₁ * eGamma⁻¹ * ((∫ u in (1 / k₁)..(θ - 1 / k₁),
              richertWeight k₂ u * F (k₁ * (θ - u)) / u) +
              (∫ u in (θ - 1 / k₁)..θ, richertWeight k₂ u * F (k₁ * (θ - u)) / u)) := by
          rw [← h1]
          exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hk_e_pos)
        exact lt_of_lt_of_le hstrict hle_rhs
      linarith
    · have hk₂_eq2 : k₂ = 2 := le_antisymm (not_lt.mp hk₂_gt2) hk₂_ge2
      subst hk₂_eq2
      have hθ_eq : θ = 1 / 2 := le_antisymm hθ_half (by simpa using hsupp)
      subst hθ_eq
      set a_t : ℝ := 1 / 2 - 1 / k₁
      set b_t : ℝ := 1 / 2 - 1 / (2 * k₁)
      have hat_bt : a_t < b_t := by
        dsimp only [a_t, b_t]
        have : 1 / (2 * k₁) < 1 / k₁ := by
          rw [div_lt_div_iff₀ (by positivity) hk₁]; linarith
        linarith
      have hmax_eq : max (1 / k₁) (1 / 2 - 1 / k₁) = a_t := max_eq_right (le_of_lt hab)
      rw [hmax_eq] at hInt_mid hInt_tail
      unfold weightedSieveMainTerm
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hInt_mid hInt_tail).symm
      rw [hsplit]
      have hmid_nonpos : (3 - (2 : ℝ)) * k₁ * eGamma⁻¹ * f (k₁ * (1 / 2)) -
          k₁ * eGamma⁻¹ * ∫ u in (1 / k₁)..a_t,
            richertWeight 2 u * F (k₁ * (1 / 2 - u)) / u ≤ 0 := by
        have hcont_ker : ContinuousOn (fun u : ℝ => 2 * eGamma / (k₁ * u * (1 / 2 - u)))
            (Set.Icc (1 / k₁) a_t) := by
          refine ContinuousOn.div continuousOn_const
            ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
          intro u hu; rw [Set.mem_Icc] at hu
          exact mul_ne_zero (mul_ne_zero (ne_of_gt hk₁)
            (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hk₁) hu.1)))
            (ne_of_gt (by dsimp only [a_t] at hu; linarith [hu.2, div_pos one_pos hk₁]))
        have hInt_b : IntervalIntegrable
            (fun u => richertWeight 2 u * (2 * eGamma / (k₁ * u * (1 / 2 - u))))
            volume (1 / k₁) a_t :=
          (((continuous_richertWeight 2).continuousOn).mul hcont_ker).intervalIntegrable_of_Icc
            (le_of_lt hab)
        have hInt_r : IntervalIntegrable
            (fun u => richertWeight 2 (1 / 2 - u) * (2 * eGamma / (k₁ * u * (1 / 2 - u))))
            volume (1 / k₁) a_t :=
          ((((continuous_richertWeight 2).comp (continuous_const.sub continuous_id)).continuousOn).mul
            hcont_ker).intervalIntegrable_of_Icc (le_of_lt hab)
        have hm1 : (∫ u in (1 / k₁)..a_t,
              richertWeight 2 u * (2 * eGamma / (k₁ * u * (1 / 2 - u)))) ≤
            ∫ u in (1 / k₁)..a_t, richertWeight 2 u * F (k₁ * (1 / 2 - u)) / u := by
          refine intervalIntegral.integral_mono_on (le_of_lt hab) hInt_b hInt_mid fun u hu => ?_
          rw [Set.mem_Icc] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
          have hθu_pos : 0 < (1 : ℝ) / 2 - u := by
            dsimp only [a_t] at hu; linarith [hu.2, div_pos one_pos hk₁]
          calc richertWeight 2 u * (2 * eGamma / (k₁ * u * (1 / 2 - u)))
              = richertWeight 2 u * (2 * eGamma / (k₁ * (1 / 2 - u))) / u := by rw [mul_right_comm k₁ u, ← div_div, ← mul_div_assoc]
            _ ≤ richertWeight 2 u * F (k₁ * (1 / 2 - u)) / u :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hJR.F_ge_inv _ (mul_pos hk₁ hθu_pos))
                      (le_max_left 0 _)) (le_of_lt hu_pos)
        have hr1 : (∫ u in (1 / k₁)..a_t,
              richertWeight 2 (1 / 2 - u) * (2 * eGamma / (k₁ * u * (1 / 2 - u)))) =
            ∫ u in (1 / k₁)..a_t,
              richertWeight 2 u * (2 * eGamma / (k₁ * u * (1 / 2 - u))) := by
          have hc := intervalIntegral.integral_comp_sub_left
            (fun x => richertWeight 2 x * (2 * eGamma / (k₁ * x * (1 / 2 - x))))
            (1 / 2) (a := 1 / k₁) (b := a_t)
          have he1 : (1 : ℝ) / 2 - a_t = 1 / k₁ := by dsimp only [a_t]; ring
          rw [he1] at hc
          refine Eq.trans ?_ hc
          refine intervalIntegral.integral_congr fun u _ => ?_
          have hd : (1 : ℝ) / 2 - (1 / 2 - u) = u := by ring
          rw [hd]; ring
        have hci : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (1 / 2 - u)))
            (Set.Icc (1 / k₁) a_t) := by
          refine ContinuousOn.div continuousOn_const
            (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
          intro u hu; rw [Set.mem_Icc] at hu
          exact mul_ne_zero (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hk₁) hu.1))
            (ne_of_gt (by dsimp only [a_t] at hu; linarith [hu.2, div_pos one_pos hk₁]))
        have hsl : (∫ u in (1 / k₁)..a_t, (2 * eGamma / k₁) * (1 / (u * (1 / 2 - u)))) ≤
            (∫ u in (1 / k₁)..a_t, richertWeight 2 u * (2 * eGamma / (k₁ * u * (1 / 2 - u)))) +
            (∫ u in (1 / k₁)..a_t,
              richertWeight 2 (1 / 2 - u) * (2 * eGamma / (k₁ * u * (1 / 2 - u)))) := by
          rw [← intervalIntegral.integral_add hInt_b hInt_r]
          refine intervalIntegral.integral_mono_on (le_of_lt hab)
            ((continuousOn_const.mul hci).intervalIntegrable_of_Icc (le_of_lt hab))
            (hInt_b.add hInt_r) fun u hu => ?_
          rw [Set.mem_Icc] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁) hu.1
          have hθu_pos : 0 < (1 : ℝ) / 2 - u := by
            dsimp only [a_t] at hu; linarith [hu.2, div_pos one_pos hk₁]
          have hcov : (1 : ℝ) ≤ richertWeight 2 u + richertWeight 2 (1 / 2 - u) := by
            have := le_max_right 0 (1 - 2 * u)
            have := le_max_right 0 (1 - 2 * (1 / 2 - u))
            unfold richertWeight; linarith
          have hkn : 0 ≤ 2 * eGamma / (k₁ * u * (1 / 2 - u)) := by positivity
          calc (2 * eGamma / k₁) * (1 / (u * (1 / 2 - u)))
              = 1 * (2 * eGamma / (k₁ * u * (1 / 2 - u))) := by rw [div_mul_div_comm, mul_one, ← mul_assoc k₁, one_mul]
            _ ≤ (richertWeight 2 u + richertWeight 2 (1 / 2 - u)) *
                  (2 * eGamma / (k₁ * u * (1 / 2 - u))) := mul_le_mul_of_nonneg_right hcov hkn
            _ = _ := by ring
        rw [hr1, intervalIntegral.integral_const_mul,
          integral_inv_mul_sub_theta hk₁ (by norm_num) hs_gt2] at hsl
        have hf_ub := hJR.f_le_log_of_le_four _ hs_gt2 hs4
        have hl1 : (3 - (2 : ℝ)) * k₁ * eGamma⁻¹ * f (k₁ * (1 / 2)) ≤
            4 * Real.log (k₁ * (1 / 2) - 1) := by
          calc (3 - (2 : ℝ)) * k₁ * eGamma⁻¹ * f (k₁ * (1 / 2))
              ≤ (3 - (2 : ℝ)) * k₁ * eGamma⁻¹ *
                  (2 * eGamma * Real.log (k₁ * (1 / 2) - 1) / (k₁ * (1 / 2))) :=
                mul_le_mul_of_nonneg_left hf_ub (by positivity)
            _ = 4 * Real.log (k₁ * (1 / 2) - 1) := by
                have h32 : (3 : ℝ) - 2 = 1 := by norm_num
                rw [h32]
                have he_ne := ne_of_gt he_pos; have hk_ne := ne_of_gt hk₁; field_simp; ring
        have hr2 : 4 * Real.log (k₁ * (1 / 2) - 1) ≤
            k₁ * eGamma⁻¹ * ∫ u in (1 / k₁)..a_t,
              richertWeight 2 u * F (k₁ * (1 / 2 - u)) / u := by
          have hhalf : (eGamma / k₁) * (4 * Real.log (k₁ * (1 / 2) - 1)) ≤
              ∫ u in (1 / k₁)..a_t, richertWeight 2 u * F (k₁ * (1 / 2 - u)) / u := by
            refine le_trans ?_ hm1
            have : (2 : ℝ) / (1 / 2) = 4 := by norm_num
            rw [this, mul_div_assoc 2 eGamma k₁] at hsl; linarith
          calc 4 * Real.log (k₁ * (1 / 2) - 1)
              = k₁ * eGamma⁻¹ * ((eGamma / k₁) * (4 * Real.log (k₁ * (1 / 2) - 1))) := by
                have he_ne := ne_of_gt he_pos; have hk_ne := ne_of_gt hk₁; field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (le_of_lt hk_e_pos)
        linarith
      have htail_pos : 0 < ∫ u in a_t..(1 / 2),
          richertWeight 2 u * F (k₁ * (1 / 2 - u)) / u := by
        have hstep_c : ContinuousOn (fun u : ℝ => richertWeight 2 u * 2)
            (Set.Icc a_t (1 / 2)) :=
          ((continuous_richertWeight 2).continuousOn).mul continuousOn_const
        have hm_t : (∫ u in a_t..(1 / 2), richertWeight 2 u * 2) ≤
            ∫ u in a_t..(1 / 2), richertWeight 2 u * F (k₁ * (1 / 2 - u)) / u := by
          refine intervalIntegral.integral_mono_on (by dsimp only [a_t]; linarith [div_pos one_pos hk₁])
            (hstep_c.intervalIntegrable_of_Icc (by dsimp only [a_t]; linarith [div_pos one_pos hk₁]))
            hInt_tail fun u hu => ?_
          rw [Set.mem_Icc] at hu
          have hu_pos : 0 < u := lt_trans (div_pos one_pos hk₁) (lt_of_lt_of_le hab hu.1)
          by_cases hu_half : u = 1 / 2
          · subst hu_half; simp [richertWeight]
          · have hlt_h : u < 1 / 2 := lt_of_le_of_ne hu.2 hu_half
            have hF1 : 1 ≤ F (k₁ * (1 / 2 - u)) := hJR.F_ge_one _ (mul_pos hk₁ (by linarith))
            have hinv_ge2 : (2 : ℝ) ≤ 1 / u := by
              rw [le_div_iff₀ hu_pos]; linarith
            calc richertWeight 2 u * 2
                ≤ richertWeight 2 u * (1 / u) :=
                  mul_le_mul_of_nonneg_left hinv_ge2 (le_max_left 0 _)
              _ = richertWeight 2 u * 1 / u := by ring
              _ ≤ richertWeight 2 u * F (k₁ * (1 / 2 - u)) / u :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF1 (le_max_left 0 _))
                    (le_of_lt hu_pos)
        have h1 : IntervalIntegrable (fun u : ℝ => richertWeight 2 u * 2) volume a_t b_t :=
          (hstep_c.mono (Set.Icc_subset_Icc_right
            (by dsimp only [b_t]; linarith [div_pos one_pos (mul_pos two_pos hk₁)]))).intervalIntegrable_of_Icc
            (le_of_lt hat_bt)
        have h2 : IntervalIntegrable (fun u : ℝ => richertWeight 2 u * 2) volume b_t (1 / 2) :=
          (hstep_c.mono (Set.Icc_subset_Icc_left (le_of_lt hat_bt))).intervalIntegrable_of_Icc
            (by dsimp only [b_t]; linarith [div_pos one_pos (mul_pos two_pos hk₁)])
        have hpos_step : 0 < ∫ u in a_t..(1 / 2), richertWeight 2 u * 2 := by
          rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
          have hr_nn : 0 ≤ ∫ u in b_t..(1 / 2), richertWeight 2 u * 2 :=
            intervalIntegral.integral_nonneg
              (by dsimp only [b_t]; linarith [div_pos one_pos (mul_pos two_pos hk₁)])
              fun u _ => mul_nonneg (le_max_left 0 _) zero_le_two
          have hl_lb : (∫ u in a_t..b_t, (1 - 2 * b_t) * 2) ≤
              ∫ u in a_t..b_t, richertWeight 2 u * 2 := by
            refine intervalIntegral.integral_mono_on (le_of_lt hat_bt)
              intervalIntegrable_const h1 fun u hu => ?_
            rw [Set.mem_Icc] at hu
            exact mul_le_mul_of_nonneg_right
              (le_trans (by linarith [hu.2]) (le_max_right 0 (1 - 2 * u))) zero_le_two
          rw [intervalIntegral.integral_const, smul_eq_mul] at hl_lb
          have hval : 1 - 2 * b_t = 1 / k₁ := by
            dsimp only [b_t]
            have hk_ne := ne_of_gt hk₁
            field_simp; ring
          rw [hval] at hl_lb
          have : 0 < (b_t - a_t) * ((1 / k₁) * 2) :=
            mul_pos (by linarith) (mul_pos (div_pos one_pos hk₁) two_pos)
          linarith
        linarith
      have : 0 < k₁ * eGamma⁻¹ * ∫ u in a_t..(1 / 2),
          richertWeight 2 u * F (k₁ * (1 / 2 - u)) / u := mul_pos hk_e_pos htail_pos
      linarith

/-- **Large-`k₁` Asymptotic Divergence Barrier (`k₁ > 2 e² / (1 - θ)`)**. -/
theorem weightedSieveMainTerm_lt_zero_of_large_sifting
    {eGamma θ k₁ lam : ℝ} {F f ψ : ℝ → ℝ}
    (hJR : JurkatRichertEnvelope eGamma F f)
    (hAdm : IsPTwoAdmissibleWeight k₁ θ lam ψ)
    (hθ_lo : (1 : ℝ) / 3 ≤ θ) (hθ_hi : θ ≤ 1 / 2)
    (hk₁_large : 2 * Real.exp 2 / (1 - θ) < k₁) (hlam : 0 < lam)
    (hInt_mid : IntervalIntegrable (fun u => ψ u * F (k₁ * (θ - u)) / u) volume
      (1 / k₁) ((1 - θ) / 2))
    (hInt_tail : IntervalIntegrable (fun u => ψ u * F (k₁ * (θ - u)) / u) volume
      ((1 - θ) / 2) θ) :
    weightedSieveMainTerm eGamma F f θ k₁ lam ψ < 0 := by
  unfold weightedSieveMainTerm
  have he_pos := hJR.eGamma_pos
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hk₁_pos : 0 < k₁ := lt_trans (div_pos (by positivity) h1mθ_pos) hk₁_large
  have hθ_pos : 0 < θ := by linarith
  have hk_e_pos : 0 < k₁ * eGamma⁻¹ := mul_pos hk₁_pos (inv_pos.mpr he_pos)
  have hmid_le_θ : (1 - θ) / 2 ≤ θ := by linarith
  have hinv_lt_mid : 1 / k₁ < (1 - θ) / 2 := by
    have h1 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    have h2 : 2 / (1 - θ) < k₁ := lt_trans (div_lt_div_of_pos_right (by linarith) h1mθ_pos) hk₁_large
    rw [div_lt_iff₀ hk₁_pos]
    have h3 := (div_lt_iff₀ h1mθ_pos).mp h2
    linarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hInt_mid hInt_tail).symm
  rw [hsplit]
  have htail_nn : 0 ≤ ∫ u in ((1 - θ) / 2)..θ, ψ u * F (k₁ * (θ - u)) / u := by
    refine intervalIntegral.integral_nonneg hmid_le_θ fun u hu => ?_
    rw [Set.mem_Icc] at hu
    have hu_pos : 0 < u := lt_trans (div_pos one_pos hk₁_pos) (lt_of_lt_of_le hinv_lt_mid hu.1)
    by_cases huθ : u = θ
    · subst huθ; simp [hAdm.supp_lt_theta u (le_refl u)]
    · have hθu_pos : 0 < k₁ * (θ - u) := mul_pos hk₁_pos (by linarith [hu.2, Ne.lt_of_le huθ hu.2])
      have hF_nn : 0 ≤ F (k₁ * (θ - u)) := le_trans zero_le_one (hJR.F_ge_one _ hθu_pos)
      exact div_nonneg (mul_nonneg (hAdm.nonneg u) hF_nn) (le_of_lt hu_pos)
  have hcont_inv : ContinuousOn (fun u : ℝ => (lam / 2) * u⁻¹)
      (Set.Icc (1 / k₁) ((1 - θ) / 2)) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id ?_)
    intro u hu
    rw [Set.mem_Icc] at hu
    exact ne_of_gt (lt_of_lt_of_le (div_pos one_pos hk₁_pos) hu.1)
  have hInt_inv : IntervalIntegrable (fun u => (lam / 2) * u⁻¹) volume (1 / k₁) ((1 - θ) / 2) :=
    hcont_inv.intervalIntegrable_of_Icc (le_of_lt hinv_lt_mid)
  have hmono : (∫ u in (1 / k₁)..((1 - θ) / 2), (lam / 2) * u⁻¹) ≤
      ∫ u in (1 / k₁)..((1 - θ) / 2), ψ u * F (k₁ * (θ - u)) / u := by
    refine intervalIntegral.integral_mono_on (le_of_lt hinv_lt_mid) hInt_inv hInt_mid fun u hu => ?_
    rw [Set.mem_Icc] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hk₁_pos) hu.1
    by_cases huθ : u < θ
    · have h1m2u_ge_θ : θ ≤ 1 - 2 * u := by linarith [hu.2]
      have h1m2u_ge_inv : 1 / k₁ ≤ 1 - 2 * u :=
        le_trans (le_of_lt (lt_of_lt_of_le hinv_lt_mid hmid_le_θ)) h1m2u_ge_θ
      have hcover := hAdm.three_factor_cover u u (1 - 2 * u) hu.1 hu.1 h1m2u_ge_inv (by ring)
      rw [hAdm.supp_lt_theta (1 - 2 * u) h1m2u_ge_θ, add_zero] at hcover
      have hψ_half : lam / 2 ≤ ψ u := by linarith
      have hF1 : 1 ≤ F (k₁ * (θ - u)) := hJR.F_ge_one _ (mul_pos hk₁_pos (by linarith))
      calc (lam / 2) * u⁻¹ = (lam / 2) * 1 / u := by ring
        _ ≤ ψ u * F (k₁ * (θ - u)) / u :=
              div_le_div_of_nonneg_right (mul_le_mul hψ_half hF1 zero_le_one (hAdm.nonneg u))
                (le_of_lt hu_pos)
    · have hu_eq_θ : u = θ := le_antisymm (le_trans hu.2 hmid_le_θ) (not_lt.mp huθ)
      have hθ_third : θ = 1 / 3 := by linarith [hu.2]
      have h1k_third : 1 / k₁ ≤ 1 / 3 := by linarith [hu.1, hu_eq_θ]
      have hcover := hAdm.three_factor_cover (1 / 3) (1 / 3) (1 / 3)
        h1k_third h1k_third h1k_third (by norm_num)
      rw [← hθ_third, hAdm.supp_lt_theta θ (le_refl θ)] at hcover
      linarith
  rw [intervalIntegral.integral_const_mul,
    integral_inv_of_pos (div_pos one_pos hk₁_pos) (by positivity)] at hmono
  have hratio_gt : Real.exp 2 < ((1 - θ) / 2) / (1 / k₁) := by
    have hk_ne : k₁ ≠ 0 := ne_of_gt hk₁_pos
    have hsimp : ((1 - θ) / 2) / (1 / k₁) = k₁ * (1 - θ) / 2 := by field_simp
    rw [hsimp]
    have := (div_lt_iff₀ h1mθ_pos).mp hk₁_large
    linarith
  have hlog_gt2 : 2 < Real.log (((1 - θ) / 2) / (1 / k₁)) := by
    have := Real.log_lt_log (Real.exp_pos 2) hratio_gt
    rwa [Real.log_exp] at this
  have hint_gt_lam : lam < ∫ u in (1 / k₁)..((1 - θ) / 2), ψ u * F (k₁ * (θ - u)) / u := by
    have : lam < (lam / 2) * Real.log (((1 - θ) / 2) / (1 / k₁)) := by nlinarith
    linarith
  have hf1 : f (k₁ * θ) ≤ 1 := hJR.f_le_one _ (mul_pos hk₁_pos hθ_pos)
  have hlhs_le : lam * k₁ * eGamma⁻¹ * f (k₁ * θ) ≤ k₁ * eGamma⁻¹ * lam := by
    calc lam * k₁ * eGamma⁻¹ * f (k₁ * θ)
        ≤ lam * k₁ * eGamma⁻¹ * 1 := mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = k₁ * eGamma⁻¹ * lam := by ring
  have hrhs_gt : k₁ * eGamma⁻¹ * lam <
      k₁ * eGamma⁻¹ * ((∫ u in (1 / k₁)..((1 - θ) / 2), ψ u * F (k₁ * (θ - u)) / u) +
        (∫ u in ((1 - θ) / 2)..θ, ψ u * F (k₁ * (θ - u)) / u)) :=
    mul_lt_mul_of_pos_left (by linarith) hk_e_pos
  linarith

/-- **Square-vs.-Cube Distribution Dichotomy (`θ = 2/3` Positive Main Term for Richert's Sieve)**:
At the cube-interval distribution level `θ = 2 / 3`, for Euler constant `eGamma ∈ [3 / 2, 9 / 5]`
(`e^γ ≈ 1.78107`), Richert's logarithmic weighted linear sieve at `(k₁, k₂) = (6, 5 / 2)` evaluates
to `(3 / 2) * Real.log 3 - Real.log (12288 / 3125) > 0`. -/
theorem richert_cube_level_two_thirds_pos {eGamma : ℝ}
    (he_lo : (3 : ℝ) / 2 ≤ eGamma) (he_hi : eGamma ≤ 9 / 5) :
    0 < weightedSieveMainTerm eGamma (jrUpperExplicit eGamma) (jrLowerExplicit eGamma)
      (2 / 3) 6 (3 - 5 / 2) (richertWeight (5 / 2)) := by
  have he_pos : 0 < eGamma := by linarith
  have he_ne : eGamma ≠ 0 := ne_of_gt he_pos
  unfold weightedSieveMainTerm
  have hs_eq : (6 : ℝ) * (2 / 3) = 4 := by norm_num
  rw [hs_eq]
  have hlog3_lt : Real.log 3 < 10 / 9 := by
    have hq : 1 + (10 : ℝ) / 27 + ((10 : ℝ) / 27) ^ 2 / 2 + ((10 : ℝ) / 27) ^ 3 / 6 ≤
        Real.exp (10 / 27) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (10 : ℝ) / 27) (by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hcube : (1 + (10 : ℝ) / 27 + ((10 : ℝ) / 27) ^ 2 / 2 + ((10 : ℝ) / 27) ^ 3 / 6) ^ 3 ≤
        (Real.exp (10 / 27)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hq 3
    rw [← Real.exp_nat_mul] at hcube
    have hmul : (3 : ℕ) * ((10 : ℝ) / 27) = 10 / 9 := by norm_num
    rw [hmul] at hcube
    have hlt := Real.log_lt_log (by norm_num) (lt_of_lt_of_le (by norm_num : (3 : ℝ) < _) hcube)
    rwa [Real.log_exp] at hlt
  have hjr4 : jrLowerExplicit eGamma 4 = 2 * eGamma * Real.log 3 / 4 := by
    unfold jrLowerExplicit
    have hnot2 : ¬ (4 : ℝ) ≤ 2 := by norm_num
    have hle4 : (4 : ℝ) ≤ 4 := le_refl 4
    have h4sub : (4 : ℝ) - 1 = 3 := by norm_num
    simp only [hnot2, ↓reduceIte, hle4, h4sub]
    refine min_eq_right ?_
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  rw [hjr4]
  let g1 : ℝ → ℝ := fun u => (eGamma / 6) * (3 / u - 2 / (2 / 3 - u))
  have heq1 : Set.EqOn
      (fun u : ℝ => richertWeight (5 / 2) u * jrUpperExplicit eGamma (6 * (2 / 3 - u)) / u)
      g1 (Set.Icc (1 / 6) (2 / 5)) := by
    intro u hu
    rw [Set.mem_Icc] at hu
    have h1 : richertWeight (5 / 2) u = 1 - (5 / 2) * u := max_eq_right (by linarith [hu.2])
    have hs_pos : 0 < 6 * ((2 : ℝ) / 3 - u) := by linarith [hu.2]
    have h2 : jrUpperExplicit eGamma (6 * (2 / 3 - u)) = 2 * eGamma / (6 * (2 / 3 - u)) := by
      unfold jrUpperExplicit
      refine max_eq_right ?_
      rw [le_div_iff₀ hs_pos]; linarith [hu.1]
    dsimp only [g1]
    rw [h1, h2]
    have hu_ne : u ≠ 0 := by linarith [hu.1]
    have h23_ne : (2 : ℝ) / 3 - u ≠ 0 := by linarith [hu.2]
    have h23_ne' : 2 - u * 3 ≠ 0 := by linarith [hu.2]
    have h23_ne'' : 2 - 3 * u ≠ 0 := by linarith [hu.2]
    field_simp; ring
  have hcont_g1 : ContinuousOn g1 (Set.Icc (1 / 6) (2 / 5)) := by
    refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · exact continuousOn_const.div continuousOn_id fun u hu => by
        rw [Set.mem_Icc] at hu; linarith [hu.1]
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun u hu => by
        rw [Set.mem_Icc] at hu; linarith [hu.2]
  have hInt1 : IntervalIntegrable
      (fun u : ℝ => richertWeight (5 / 2) u * jrUpperExplicit eGamma (6 * (2 / 3 - u)) / u)
      volume (1 / 6) (2 / 5) :=
    (hcont_g1.congr heq1).intervalIntegrable_of_Icc (by norm_num)
  have heq2 : Set.EqOn
      (fun u : ℝ => richertWeight (5 / 2) u * jrUpperExplicit eGamma (6 * (2 / 3 - u)) / u)
      (fun _ => (0 : ℝ)) (Set.Icc (2 / 5) (2 / 3)) := by
    intro u hu
    rw [Set.mem_Icc] at hu
    have hz : richertWeight (5 / 2) u = 0 := max_eq_left (by linarith [hu.1])
    simp [hz]
  have hInt2 : IntervalIntegrable
      (fun u : ℝ => richertWeight (5 / 2) u * jrUpperExplicit eGamma (6 * (2 / 3 - u)) / u)
      volume (2 / 5) (2 / 3) :=
    (continuousOn_const.congr heq2).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have hint2_zero : (∫ u in ((2 : ℝ) / 5)..(2 / 3),
      richertWeight (5 / 2) u * jrUpperExplicit eGamma (6 * (2 / 3 - u)) / u) = 0 := by
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le (by norm_num)]; exact heq2)]
    simp
  rw [hint2_zero, add_zero]
  have hint1_eq : (∫ u in ((1 : ℝ) / 6)..(2 / 5),
      richertWeight (5 / 2) u * jrUpperExplicit eGamma (6 * (2 / 3 - u)) / u) =
      ∫ u in ((1 : ℝ) / 6)..(2 / 5), g1 u :=
    intervalIntegral.integral_congr (by rw [Set.uIcc_of_le (by norm_num)]; exact heq1)
  rw [hint1_eq]
  -- Evaluate ∫_{1/6}^{2/5} g1(u) du via antiderivative H(u) = (eGamma / 6) * (3 * log u + 2 * log (2/3 - u))
  let H : ℝ → ℝ := fun u => (eGamma / 6) * (3 * Real.log u + 2 * Real.log (2 / 3 - u))
  have hderivH : ∀ u ∈ Set.uIcc ((1 : ℝ) / 6) (2 / 5), HasDerivAt H (g1 u) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have h23_pos : 0 < (2 : ℝ) / 3 - u := by linarith [hu.2]
    have hd1 := (Real.hasDerivAt_log (ne_of_gt hu_pos)).const_mul 3
    have hd_sub : HasDerivAt (fun x : ℝ => (2 : ℝ) / 3 - x) (-1) u := by
      convert (hasDerivAt_const u ((2 : ℝ) / 3)).sub (hasDerivAt_id u) using 1
      · ext x; simp
      · norm_num
    have hd2 := ((Real.hasDerivAt_log (ne_of_gt h23_pos)).comp u hd_sub).const_mul 2
    have hdH := (hd1.add hd2).const_mul (eGamma / 6)
    convert hdH using 1
    · ext y
      simp only [H, Pi.add_apply, Function.comp_apply]
    · dsimp only [g1]
      rw [div_eq_mul_inv (3 : ℝ) u, div_eq_mul_inv (2 : ℝ) ((2 : ℝ) / 3 - u)]
      ring
  have hcont_uIcc : ContinuousOn g1 (Set.uIcc ((1 : ℝ) / 6) (2 / 5)) := by
    rwa [Set.uIcc_of_le (by norm_num)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivH hcont_uIcc.intervalIntegrable]
  -- Simplify H(2/5) - H(1/6) = (eGamma / 6) * Real.log (12288 / 3125)
  have hdiff_H : (eGamma / 6) * (3 * Real.log (2 / 5) + 2 * Real.log (2 / 3 - 2 / 5)) -
      (eGamma / 6) * (3 * Real.log (1 / 6) + 2 * Real.log (2 / 3 - 1 / 6)) =
      (eGamma / 6) * Real.log (12288 / 3125) := by
    have hsub1 : (2 : ℝ) / 3 - 2 / 5 = 4 / 15 := by norm_num
    have hsub2 : (2 : ℝ) / 3 - 1 / 6 = 1 / 2 := by norm_num
    rw [hsub1, hsub2]
    have hl1 : 3 * Real.log ((2 : ℝ) / 5) - 3 * Real.log ((1 : ℝ) / 6) =
        Real.log (((12 : ℝ) / 5) ^ 3) := by
      rw [Real.log_pow, ← mul_sub, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hl2 : 2 * Real.log ((4 : ℝ) / 15) - 2 * Real.log ((1 : ℝ) / 2) =
        Real.log (((8 : ℝ) / 15) ^ 2) := by
      rw [Real.log_pow, ← mul_sub, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hlin : (eGamma / 6) * (3 * Real.log (2 / 5) + 2 * Real.log (4 / 15)) -
        (eGamma / 6) * (3 * Real.log (1 / 6) + 2 * Real.log (1 / 2)) =
        (eGamma / 6) * ((3 * Real.log (2 / 5) - 3 * Real.log (1 / 6)) +
          (2 * Real.log (4 / 15) - 2 * Real.log (1 / 2))) := by ring
    rw [hlin, hl1, hl2, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hdiff_H]
  -- Now compare (3 - 5/2) * 6 * eGamma⁻¹ * (2 * eGamma * log 3 / 4) - 6 * eGamma⁻¹ * ((eGamma / 6) * log (12288 / 3125))
  have halg_final : (3 - (5 : ℝ) / 2) * 6 * eGamma⁻¹ * (2 * eGamma * Real.log 3 / 4) -
      6 * eGamma⁻¹ * ((eGamma / 6) * Real.log (12288 / 3125)) =
      (3 / 2) * Real.log 3 - Real.log (12288 / 3125) := by
    field_simp; ring
  rw [halg_final]
  -- Prove Real.log (12288 / 3125) < (3 / 2) * Real.log 3 by squaring: (12288 / 3125)^2 < 3^3 = 27!
  have hsq_lt : Real.log (((12288 : ℝ) / 3125) ^ 2) < Real.log ((3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hsq_lt
  push_cast at hsq_lt
  linarith

end TruthMines.LegendreSquareIntervalSieves
