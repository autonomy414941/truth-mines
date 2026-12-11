import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Maynard–Tao Multidimensional Sieve Ratio Ceiling and Phase-Transition Barriers

Formalizes the true `d`-dimensional Lebesgue standard simplex `Δ_d ⊂ ℝ^d`, the continuous
Maynard–Tao multidimensional Selberg sieve functionals `I_d(F)`, `J_{d,i}(F)`, and
`M_d(F) = (∑_i J_{d,i}(F)) / I_d(F)` (Maynard, *Ann. of Math.* 181, 2015; Polymath8b, *Res. Math.
Sci.* 1:12, 2014), and proves the sharp universal variational ceiling together with all three exact
dimensional phase-transition barriers:

1. **Universal Polymath8b Simplex Variational Bound (`maynardTaoRatio_le_polymath8bCeiling`)**:
   for every dimension `d = k + 1 ≥ 2` and every continuous test function `F : (Fin (k + 1) → ℝ) → ℝ`
   with `I_{k+1}(F) > 0`,
   `M_{k+1}(F) ≤ (k + 1) * log (k + 1) / k`.
   Proved directly on Lebesgue product measure via the affine fiber weight
   `w_i(t) = (1 - ∑_{j ≠ i} t_j) + k * t_i`, which satisfies both the constant fiber reciprocal
   integral `∫_0^L ds / (L + k * s) = log (k + 1) / k` and the exact simplex partition identity
   `∑_{i=1}^{k+1} w_i(t) = k + 1`.
2. **Exact Twin-Prime Dimension Barrier (`maynardTao_k2_twin_prime_barrier`)**:
   at `d = 2` (twin primes `{0, 2}`), `M_2(F) ≤ 2 * log 2 < 7 / 5 < 2 ≤ 2 / ϑ` for all `ϑ ∈ (0, 1]`.
3. **Exact Elliott–Halberstam Phase Transition (`polymath8bCeiling_lt_two_iff`, `d ≤ 4`)**:
   for `d ≥ 2`, `d * log d / (d - 1) < 2 ↔ d ≤ 4`; hence even assuming full Elliott–Halberstam
   (`ϑ = 1`, threshold `2 / ϑ = 2`), standard Maynard–Tao simplex weights cannot detect prime pairs
   for `d ∈ {2, 3, 4}` (`H(2) = 2`, `H(3) = 6`, `H(4) = 8`), making `d = 5` (`H(5) = 12`) optimal.
4. **Exact Bombieri–Vinogradov Phase Transition (`polymath8bCeiling_lt_four_iff`, `d ≤ 50`) &
   Three-Prime Phase Transition (`polymath8bCeiling_lt_eight_iff`, `d ≤ 2972`)**:
   - `d * log d / (d - 1) < 4 ↔ d ≤ 50`, ruling out standard simplex sieves under Bombieri–Vinogradov
     alone (`ϑ ≤ 1/2`, threshold `4`) at both the Polymath8b dimension `d = 50` (`H(50) = 246`) and
     the Stadlmann dimension `d = 49` (`H(49) = 240`), proving that enlarged simplices or modified
     smooth-modulus distribution estimates beyond `ϑ = 1/2` are mathematically indispensable.
   - `d * log d / (d - 1) < 8 ↔ d ≤ 2972`, ruling out `3`-prime detection (`m = 3`, threshold
     `4 / ϑ = 8` at `ϑ = 1/2`) on the standard simplex for all `2 ≤ d ≤ 2972`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.TwinPrimeSieveAndParityBarriers

open MeasureTheory MeasureTheory.Measure Finset

/-! ## Section 1: Standard `d`-simplex and Maynard–Tao Lebesgue sieve functionals -/

/-- The standard `d`-dimensional simplex `Δ_d = {t ∈ ℝ^d | (∀ i, 0 ≤ t_i) ∧ ∑_i t_i ≤ 1}`. -/
def stdSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {t | (∀ i : Fin d, 0 ≤ t i) ∧ ∑ i : Fin d, t i ≤ 1}

lemma isClosed_stdSimplex (d : ℕ) : IsClosed (stdSimplex d) := by
  have h1 : IsClosed {t : Fin d → ℝ | ∀ i : Fin d, 0 ≤ t i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {t : Fin d → ℝ | ∑ i : Fin d, t i ≤ 1} :=
    isClosed_le (continuous_finsetSum univ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

lemma stdSimplex_subset_unitBox (d : ℕ) :
    stdSimplex d ⊆ Set.Icc (0 : Fin d → ℝ) (fun _ => 1) := by
  intro t ⟨hnonneg, hsum⟩
  refine ⟨fun i => hnonneg i, fun i => ?_⟩
  have hle_sum : t i ≤ ∑ j : Fin d, t j :=
    single_le_sum (fun j _ => hnonneg j) (mem_univ i)
  exact le_trans hle_sum hsum

lemma isCompact_stdSimplex (d : ℕ) : IsCompact (stdSimplex d) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_stdSimplex d) (stdSimplex_subset_unitBox d)

lemma measurableSet_stdSimplex (d : ℕ) : MeasurableSet (stdSimplex d) :=
  (isClosed_stdSimplex d).measurableSet

/-- Coordinate insertion characterization of membership in `Δ_{k+1}`:
`i.insertNth s y ∈ Δ_{k+1} ↔ y ∈ Δ_k ∧ s ∈ [0, 1 - ∑_j y_j]`. -/
lemma insertNth_mem_stdSimplex_iff {k : ℕ} (i : Fin (k + 1)) (s : ℝ) (y : Fin k → ℝ) :
    i.insertNth s y ∈ stdSimplex (k + 1) ↔
      y ∈ stdSimplex k ∧ s ∈ Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j) := by
  change ((∀ _, _) ∧ _) ↔ ((∀ _, _) ∧ _) ∧ (0 ≤ s ∧ s ≤ _)
  rw [i.forall_iff_succAbove, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨hs0, hy0⟩, hsum⟩
    refine ⟨⟨hy0, ?_⟩, ⟨hs0, by linarith⟩⟩
    linarith
  · rintro ⟨⟨hy0, _⟩, ⟨hs0, hs_upper⟩⟩
    exact ⟨⟨hs0, hy0⟩, by linarith⟩

/-- Maynard–Tao denominator functional `I_d(F) = ∫_{t ∈ Δ_d} F(t)^2 dt`. -/
noncomputable def maynardTaoI (d : ℕ) (F : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ t in stdSimplex d, F t ^ 2

/-- Maynard–Tao `i`-th coordinate numerator functional
`J_{k+1, i}(F) = ∫_{y ∈ Δ_k} (∫_{s ∈ [0, 1 - ∑_j y_j]} F(i.insertNth s y) ds)^2 dy`. -/
noncomputable def maynardTaoJ {k : ℕ} (F : (Fin (k + 1) → ℝ) → ℝ) (i : Fin (k + 1)) : ℝ :=
  ∫ y in stdSimplex k,
    (∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), F (i.insertNth s y)) ^ 2

/-- Maynard–Tao multidimensional sieve ratio `M_{k+1}(F) = (∑_i J_{k+1, i}(F)) / I_{k+1}(F)`. -/
noncomputable def maynardTaoRatio {k : ℕ} (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  (∑ i : Fin (k + 1), maynardTaoJ F i) / maynardTaoI (k + 1) F

/-- Polymath8b universal variational ceiling `d * log d / (d - 1)`. -/
noncomputable def polymath8bCeiling (d : ℕ) : ℝ :=
  (d : ℝ) * Real.log (d : ℝ) / ((d : ℝ) - 1)

/-! ## Section 2: Simplex Fubini slicing and 1D affine-weighted Cauchy–Schwarz -/

private lemma indicator_insertNth_integral_slice {k : ℕ} (i : Fin (k + 1))
    (G : (Fin (k + 1) → ℝ) → ℝ) (y : Fin k → ℝ) :
    (∫ s : ℝ, (stdSimplex (k + 1)).indicator G (i.insertNth s y)) =
      (stdSimplex k).indicator
        (fun y' => ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y' j), G (i.insertNth s y')) y := by
  by_cases hy : y ∈ stdSimplex k
  · rw [Set.indicator_of_mem hy, ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1
    ext s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j)
    · have hmem : i.insertNth s y ∈ stdSimplex (k + 1) :=
        (insertNth_mem_stdSimplex_iff i s y).mpr ⟨hy, hs⟩
      simp [hmem, hs]
    · have hnot : i.insertNth s y ∉ stdSimplex (k + 1) :=
        fun h => hs ((insertNth_mem_stdSimplex_iff i s y).mp h).2
      simp [hnot, hs]
  · simp only [hy, not_false_eq_true, Set.indicator_of_notMem]
    have hzero : (fun s : ℝ => (stdSimplex (k + 1)).indicator G (i.insertNth s y)) = 0 := by
      ext s
      have hnot : i.insertNth s y ∉ stdSimplex (k + 1) :=
        fun h => hy ((insertNth_mem_stdSimplex_iff i s y).mp h).1
      simp [hnot]
    rw [hzero]
    exact MeasureTheory.integral_zero ℝ ℝ

/-- Fubini slicing of `Δ_{k+1}` along any coordinate `i : Fin (k + 1)` together with integrability
of the inner fiber integral on `Δ_k`. -/
lemma stdSimplex_fubini_insertNth {k : ℕ} (i : Fin (k + 1))
    {G : (Fin (k + 1) → ℝ) → ℝ} (hG : Continuous G) :
    IntegrableOn
      (fun y : Fin k → ℝ =>
        ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), G (i.insertNth s y))
      (stdSimplex k) volume ∧
    (∫ t in stdSimplex (k + 1), G t) =
      ∫ y in stdSimplex k,
        ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), G (i.insertNth s y) := by
  have hIntOn : IntegrableOn G (stdSimplex (k + 1)) volume :=
    hG.continuousOn.integrableOn_compact (isCompact_stdSimplex (k + 1))
  have hIndInt : Integrable ((stdSimplex (k + 1)).indicator G) volume :=
    (integrable_indicator_iff (measurableSet_stdSimplex (k + 1))).mpr hIntOn
  let μ : Fin (k + 1) → Measure ℝ := fun _ => volume
  have hmp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ)))
      (volume : Measure (Fin (k + 1) → ℝ)) :=
    (measurePreserving_piFinSuccAbove μ i).symm
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm
  have hProdInt :
      Integrable (fun p : ℝ × (Fin k → ℝ) => (stdSimplex (k + 1)).indicator G (e p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hIndInt
  have he_apply : ∀ (s : ℝ) (y : Fin k → ℝ), e (s, y) = i.insertNth s y := by
    intro s y
    rfl
  have hRightInt :
      Integrable
        (fun y : Fin k → ℝ => ∫ s : ℝ, (stdSimplex (k + 1)).indicator G (i.insertNth s y))
        volume := by
    simpa [he_apply] using hProdInt.integral_prod_right
  have hRightInd :
      Integrable
        ((stdSimplex k).indicator
          (fun y' => ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y' j), G (i.insertNth s y')))
        volume := by
    convert hRightInt using 1
    ext y
    exact (indicator_insertNth_integral_slice i G y).symm
  have hSliceIntOn :
      IntegrableOn
        (fun y' => ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y' j), G (i.insertNth s y'))
        (stdSimplex k) volume :=
    (integrable_indicator_iff (measurableSet_stdSimplex k)).mp hRightInd
  refine ⟨hSliceIntOn, ?_⟩
  calc (∫ t in stdSimplex (k + 1), G t)
      = ∫ t : Fin (k + 1) → ℝ, (stdSimplex (k + 1)).indicator G t :=
          (MeasureTheory.integral_indicator (measurableSet_stdSimplex (k + 1))).symm
    _ = ∫ p : ℝ × (Fin k → ℝ), (stdSimplex (k + 1)).indicator G (e p)
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
          (hmp.integral_comp' ((stdSimplex (k + 1)).indicator G)).symm
    _ = ∫ y : Fin k → ℝ, ∫ s : ℝ, (stdSimplex (k + 1)).indicator G (i.insertNth s y) := by
          simpa [he_apply] using MeasureTheory.integral_prod_symm _ hProdInt
    _ = ∫ y : Fin k → ℝ,
          (stdSimplex k).indicator
            (fun y' => ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y' j), G (i.insertNth s y')) y := by
          congr 1
          ext y
          exact indicator_insertNth_integral_slice i G y
    _ = ∫ y in stdSimplex k,
          ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), G (i.insertNth s y) :=
          MeasureTheory.integral_indicator (measurableSet_stdSimplex k)

/-- Exact scale-invariant reciprocal integral:
for every `L > 0` and `a > 0`, `∫_{s ∈ [0, L]} (L + a * s)⁻¹ ds = log (1 + a) / a`. -/
lemma setIntegral_inv_add_mul_eq_log_div {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    (∫ s in Set.Icc (0 : ℝ) L, (L + a * s)⁻¹) = Real.log (1 + a) / a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hL_ne : L ≠ 0 := ne_of_gt hL
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
  let Φ : ℝ → ℝ := fun s => Real.log (L + a * s) / a
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) L, HasDerivAt Φ ((L + a * s)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le hL.le] at hs
    have hpos : L + a * s ≠ 0 := by
      have : 0 < L + a * s := by nlinarith [hs.1]
      exact ne_of_gt this
    have hlin : HasDerivAt (fun t : ℝ => L + a * t) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).const_add L
    have hlog : HasDerivAt Φ (a / (L + a * s) / a) s :=
      (hlin.log hpos).div_const a
    convert hlog using 1
    field_simp [ha_ne, hpos]
  have hcont : ContinuousOn (fun s : ℝ => (L + a * s)⁻¹) (Set.uIcc (0 : ℝ) L) := by
    rw [Set.uIcc_of_le hL.le]
    refine ContinuousOn.inv₀
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
    intro s hs
    exact ne_of_gt (by nlinarith [hs.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  dsimp [Φ]
  have hLL : L + a * L = (1 + a) * L := by ring
  have h0 : L + a * 0 = L := by ring
  rw [hLL, h0, Real.log_mul (by linarith) hL_ne]
  ring

/-- 1D affine-weighted Cauchy–Schwarz inequality on `[0, L]`:
for `L ≥ 0`, `a ≥ 1`, and continuous `g : ℝ → ℝ`,
`(∫_{s ∈ [0, L]} g(s) ds)^2 ≤ (log (1 + a) / a) * ∫_{s ∈ [0, L]} (L + a * s) * g(s)^2 ds`. -/
lemma sq_setIntegral_Icc_le_affineWeight {L a : ℝ} (hL : 0 ≤ L) (ha : 1 ≤ a)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s in Set.Icc (0 : ℝ) L, g s) ^ 2 ≤
      (Real.log (1 + a) / a) * ∫ s in Set.Icc (0 : ℝ) L, (L + a * s) * g s ^ 2 := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp
  · have ha_pos : 0 < a := by linarith
    have h1a_gt1 : 1 < 1 + a := by linarith
    have hC_pos : 0 < Real.log (1 + a) / a :=
      div_pos (Real.log_pos h1a_gt1) ha_pos
    have hC_ne : Real.log (1 + a) / a ≠ 0 := ne_of_gt hC_pos
    let C : ℝ := Real.log (1 + a) / a
    let I_g : ℝ := ∫ s in Set.Icc (0 : ℝ) L, g s
    let lam : ℝ := I_g / C
    have hinv_int_eq : (∫ s in Set.Icc (0 : ℝ) L, (L + a * s)⁻¹) = C :=
      setIntegral_inv_add_mul_eq_log_div hL_pos ha_pos
    let f1 : ℝ → ℝ := fun s => (L + a * s) * g s ^ 2
    let f2 : ℝ → ℝ := fun s => (2 * lam) * g s
    let f3 : ℝ → ℝ := fun s => lam ^ 2 * (L + a * s)⁻¹
    have hf1_int : IntegrableOn f1 (Set.Icc 0 L) volume :=
      ((continuous_const.add (continuous_const.mul continuous_id)).mul (hg.pow 2)).continuousOn
        |>.integrableOn_compact isCompact_Icc
    have hf2_int : IntegrableOn f2 (Set.Icc 0 L) volume :=
      (continuous_const.mul hg).continuousOn.integrableOn_compact isCompact_Icc
    have hf3_contOn : ContinuousOn f3 (Set.Icc 0 L) := by
      refine continuousOn_const.mul ?_
      refine ContinuousOn.inv₀
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
      intro s hs
      exact ne_of_gt (by nlinarith [hs.1])
    have hf3_int : IntegrableOn f3 (Set.Icc 0 L) volume :=
      hf3_contOn.integrableOn_compact isCompact_Icc
    have hquad_nonneg :
        0 ≤ ∫ s in Set.Icc (0 : ℝ) L, ((f1 s - f2 s) + f3 s) := by
      refine MeasureTheory.setIntegral_nonneg measurableSet_Icc fun s hs => ?_
      have hpos : 0 < L + a * s := by nlinarith [hs.1]
      have hp_ne : L + a * s ≠ 0 := ne_of_gt hpos
      have hid : (f1 s - f2 s) + f3 s = (L + a * s) * (g s - lam / (L + a * s)) ^ 2 := by
        dsimp [f1, f2, f3]
        field_simp [hp_ne]
        ring
      rw [hid]
      exact mul_nonneg hpos.le (sq_nonneg _)
    have hsplit1 :
        (∫ s in Set.Icc (0 : ℝ) L, ((f1 s - f2 s) + f3 s)) =
          (∫ s in Set.Icc (0 : ℝ) L, (f1 s - f2 s)) + (∫ s in Set.Icc (0 : ℝ) L, f3 s) :=
      MeasureTheory.integral_add (hf1_int.sub hf2_int) hf3_int
    have hsplit2 :
        (∫ s in Set.Icc (0 : ℝ) L, (f1 s - f2 s)) =
          (∫ s in Set.Icc (0 : ℝ) L, f1 s) - (∫ s in Set.Icc (0 : ℝ) L, f2 s) :=
      MeasureTheory.integral_sub hf1_int hf2_int
    rw [hsplit1, hsplit2] at hquad_nonneg
    have h2_eq : (∫ s in Set.Icc (0 : ℝ) L, f2 s) = (2 * lam) * I_g :=
      MeasureTheory.integral_const_mul (2 * lam) g
    have h3_eq : (∫ s in Set.Icc (0 : ℝ) L, f3 s) = lam ^ 2 * C := by
      dsimp [f3]
      rw [MeasureTheory.integral_const_mul, hinv_int_eq]
    rw [h2_eq, h3_eq] at hquad_nonneg
    have hlam_simp : (2 * lam) * I_g - lam ^ 2 * C = I_g ^ 2 / C := by
      dsimp [lam]
      field_simp [hC_ne]
      ring
    have hineq : I_g ^ 2 / C ≤ ∫ s in Set.Icc (0 : ℝ) L, f1 s := by linarith
    have hmul := (div_le_iff₀ hC_pos).mp hineq
    dsimp [I_g, f1, C] at hmul
    linarith

/-! ## Section 3: Polymath8b Universal Simplex Variational Bound -/

/-- The Polymath8b affine coordinate weight `w_i(t) = (1 - ∑_j t_j) + (k + 1) * t_i` on `ℝ^{k+1}`. -/
def polymathAffineWeight {k : ℕ} (i : Fin (k + 1)) (t : Fin (k + 1) → ℝ) : ℝ :=
  (1 - ∑ j : Fin (k + 1), t j) + ((k : ℝ) + 1) * t i

lemma continuous_polymathAffineWeight {k : ℕ} (i : Fin (k + 1)) :
    Continuous (polymathAffineWeight i) := by
  unfold polymathAffineWeight
  exact (continuous_const.sub (continuous_finsetSum univ fun j _ => continuous_apply j)).add
    (continuous_const.mul (continuous_apply i))

/-- Fiber representation: `w_i(i.insertNth s y) = (1 - ∑_j y_j) + k * s`. -/
lemma polymathAffineWeight_insertNth {k : ℕ} (i : Fin (k + 1)) (s : ℝ) (y : Fin k → ℝ) :
    polymathAffineWeight i (i.insertNth s y) = (1 - ∑ j : Fin k, y j) + (k : ℝ) * s := by
  unfold polymathAffineWeight
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

/-- **Exact Simplex Partition Identity**:
`∑_{i=1}^{k+1} w_i(t) = k + 1` identically at every point `t : Fin (k + 1) → ℝ`. -/
lemma sum_polymathAffineWeight_eq {k : ℕ} (t : Fin (k + 1) → ℝ) :
    (∑ i : Fin (k + 1), polymathAffineWeight i t) = ((k + 1 : ℕ) : ℝ) := by
  unfold polymathAffineWeight
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  push_cast
  ring

/-- Coordinate-wise bound:
`J_{k+1, i}(F) ≤ (log (k + 1) / k) * ∫_{t ∈ Δ_{k+1}} w_i(t) * F(t)^2 dt` for `k ≥ 1`. -/
theorem maynardTaoJ_le_weighted_simplex_integral {k : ℕ} (hk : 1 ≤ k)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Continuous F) (i : Fin (k + 1)) :
    maynardTaoJ F i ≤
      (Real.log ((k : ℝ) + 1) / (k : ℝ)) *
        ∫ t in stdSimplex (k + 1), polymathAffineWeight i t * F t ^ 2 := by
  let G : (Fin (k + 1) → ℝ) → ℝ := fun t => polymathAffineWeight i t * F t ^ 2
  have hG_cont : Continuous G := (continuous_polymathAffineWeight i).mul (hF.pow 2)
  obtain ⟨hSliceG_int, hFubiniG⟩ := stdSimplex_fubini_insertNth i hG_cont
  obtain ⟨hSliceF_int, _⟩ := stdSimplex_fubini_insertNth i hF
  let C : ℝ := Real.log ((k : ℝ) + 1) / (k : ℝ)
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hpointwise : ∀ y ∈ stdSimplex k,
      (∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), F (i.insertNth s y)) ^ 2 ≤
        C * ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), G (i.insertNth s y) := by
    intro y hy
    have hL : 0 ≤ 1 - ∑ j : Fin k, y j := by
      have := hy.2
      linarith
    have hg_cont : Continuous (fun s : ℝ => F (i.insertNth s y)) := by
      refine hF.comp (continuous_pi ?_)
      rw [i.forall_iff_succAbove]
      refine ⟨?_, fun j => ?_⟩
      · simp only [Fin.insertNth_apply_same]
        exact continuous_id'
      · simp only [Fin.insertNth_apply_succAbove]
        exact continuous_const
    have hcs := sq_setIntegral_Icc_le_affineWeight hL hk_real hg_cont
    have h1k : 1 + (k : ℝ) = (k : ℝ) + 1 := add_comm _ _
    rw [h1k] at hcs
    have hG_eq : ∀ s : ℝ,
        ((1 - ∑ j : Fin k, y j) + (k : ℝ) * s) * F (i.insertNth s y) ^ 2 =
          G (i.insertNth s y) := by
      intro s
      dsimp [G]
      rw [polymathAffineWeight_insertNth]
    simp_rw [hG_eq] at hcs
    exact hcs
  have hRHS_int :
      IntegrableOn
        (fun y : Fin k → ℝ =>
          C * ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), G (i.insertNth s y))
        (stdSimplex k) volume :=
    hSliceG_int.const_mul C
  have hLHS_int :
      IntegrableOn
        (fun y : Fin k → ℝ =>
          (∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), F (i.insertNth s y)) ^ 2)
        (stdSimplex k) volume := by
    have hmeas :
        AEStronglyMeasurable
          (fun y : Fin k → ℝ =>
            (∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), F (i.insertNth s y)) ^ 2)
          (volume.restrict (stdSimplex k)) :=
      (continuous_pow 2).comp_aestronglyMeasurable hSliceF_int.aestronglyMeasurable
    refine hRHS_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_stdSimplex k)] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpointwise y hy
  unfold maynardTaoJ
  calc (∫ y in stdSimplex k,
          (∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), F (i.insertNth s y)) ^ 2)
      ≤ ∫ y in stdSimplex k,
          C * ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), G (i.insertNth s y) :=
        MeasureTheory.setIntegral_mono_on hLHS_int hRHS_int (measurableSet_stdSimplex k) hpointwise
    _ = C * ∫ y in stdSimplex k,
          ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, y j), G (i.insertNth s y) :=
        MeasureTheory.integral_const_mul C _
    _ = C * ∫ t in stdSimplex (k + 1), G t := by rw [← hFubiniG]

/-- **Polymath8b Universal Simplex Sum Bound**:
for every `k ≥ 1` (`d = k + 1 ≥ 2`) and every continuous `F : (Fin (k + 1) → ℝ) → ℝ`,
`∑_{i=1}^{k+1} J_{k+1, i}(F) ≤ ((k + 1) * log (k + 1) / k) * I_{k+1}(F)`. -/
theorem maynardTao_sum_J_le_polymath8bCeiling {k : ℕ} (hk : 1 ≤ k)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Continuous F) :
    (∑ i : Fin (k + 1), maynardTaoJ F i) ≤
      polymath8bCeiling (k + 1) * maynardTaoI (k + 1) F := by
  have hsum_le :
      (∑ i : Fin (k + 1), maynardTaoJ F i) ≤
        ∑ i : Fin (k + 1),
          (Real.log ((k : ℝ) + 1) / (k : ℝ)) *
            ∫ t in stdSimplex (k + 1), polymathAffineWeight i t * F t ^ 2 :=
    Finset.sum_le_sum fun i _ => maynardTaoJ_le_weighted_simplex_integral hk hF i
  rw [← mul_sum] at hsum_le
  have hInt_each : ∀ i ∈ (univ : Finset (Fin (k + 1))),
      IntegrableOn (fun t => polymathAffineWeight i t * F t ^ 2) (stdSimplex (k + 1)) volume :=
    fun i _ =>
      ((continuous_polymathAffineWeight i).mul (hF.pow 2)).continuousOn
        |>.integrableOn_compact (isCompact_stdSimplex (k + 1))
  have hsum_int :
      (∑ i : Fin (k + 1), ∫ t in stdSimplex (k + 1), polymathAffineWeight i t * F t ^ 2) =
        ((k + 1 : ℕ) : ℝ) * maynardTaoI (k + 1) F := by
    rw [← MeasureTheory.integral_finsetSum univ hInt_each]
    have hpt : ∀ t : Fin (k + 1) → ℝ,
        (∑ i : Fin (k + 1), polymathAffineWeight i t * F t ^ 2) =
          ((k + 1 : ℕ) : ℝ) * F t ^ 2 := by
      intro t
      rw [← sum_mul, sum_polymathAffineWeight_eq]
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul]
    rfl
  rw [hsum_int] at hsum_le
  have hceil_eq :
      (Real.log ((k : ℝ) + 1) / (k : ℝ)) * (((k + 1 : ℕ) : ℝ) * maynardTaoI (k + 1) F) =
        polymath8bCeiling (k + 1) * maynardTaoI (k + 1) F := by
    unfold polymath8bCeiling
    push_cast
    have hk_ne : (k : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hsub : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
    rw [hsub]
    ring
  linarith

/-- **Polymath8b Universal Simplex Ratio Ceiling**:
for every `k ≥ 1` (`d = k + 1 ≥ 2`) and every continuous `F : (Fin (k + 1) → ℝ) → ℝ` with
`0 < I_{k+1}(F)`, `M_{k+1}(F) ≤ polymath8bCeiling (k + 1)`. -/
theorem maynardTaoRatio_le_polymath8bCeiling {k : ℕ} (hk : 1 ≤ k)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Continuous F) (hI : 0 < maynardTaoI (k + 1) F) :
    maynardTaoRatio F ≤ polymath8bCeiling (k + 1) := by
  unfold maynardTaoRatio
  exact (div_le_iff₀ hI).mpr (maynardTao_sum_J_le_polymath8bCeiling hk hF)

/-! ## Section 4: Monotonicity and exact phase transitions at `d = 4`, `50`, and `2972` -/

/-- `d ↦ d * log d / (d - 1)` is monotone nondecreasing for `d ≥ 2`. -/
theorem polymath8bCeiling_mono {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hle : d₁ ≤ d₂) :
    polymath8bCeiling d₁ ≤ polymath8bCeiling d₂ := by
  let g : ℝ → ℝ := fun x => x * Real.log x / (x - 1)
  have hderiv : ∀ x : ℝ, 2 ≤ x →
      HasDerivAt g ((x - 1 - Real.log x) / (x - 1) ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x - 1 ≠ 0 := by linarith
    have hnum : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have hden : HasDerivAt (fun t : ℝ => t - 1) (1 - 0) x :=
      (hasDerivAt_id x).sub (hasDerivAt_const x 1)
    convert hnum.div hden hx1 using 1
    field_simp [hx0, hx1]
    ring
  have hcontOn : ContinuousOn g (Set.Ici (2 : ℝ)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ g (interior (Set.Ici (2 : ℝ))) :=
    fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ici (2 : ℝ)), 0 ≤ deriv g x := by
    intro x hx
    have hx2 : 2 ≤ x := interior_subset hx
    rw [(hderiv x hx2).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (2 : ℝ)) hcontOn hdiffOn hnonneg
  have hx1 : (2 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have hx12 : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hle
  have hx2 : (2 : ℝ) ≤ (d₂ : ℝ) := le_trans hx1 hx12
  exact hmono hx1 hx2 hx12

lemma polymath8bCeiling_two_lt : polymath8bCeiling 2 < 7 / 5 := by
  unfold polymath8bCeiling
  norm_num
  linarith [Real.log_two_lt_d9]

lemma polymath8bCeiling_four_lt_two : polymath8bCeiling 4 < 2 := by
  unfold polymath8bCeiling
  norm_num
  rw [Real.log_four_eq]
  linarith [Real.log_two_lt_d9]

lemma two_lt_polymath8bCeiling_five : 2 < polymath8bCeiling 5 := by
  unfold polymath8bCeiling
  norm_num
  linarith [Real.log_five_gt_d9]

/-- **Exact Elliott–Halberstam Phase Transition (`d ≤ 4`)**:
for `d ≥ 2`, `polymath8bCeiling d < 2 ↔ d ≤ 4`. -/
theorem polymath8bCeiling_lt_two_iff {d : ℕ} (hd : 2 ≤ d) :
    polymath8bCeiling d < 2 ↔ d ≤ 4 := by
  constructor
  · intro hlt
    by_contra hgt
    have h5 : 5 ≤ d := by omega
    have hge := polymath8bCeiling_mono (by decide : 2 ≤ 5) h5
    linarith [two_lt_polymath8bCeiling_five]
  · intro hle
    exact lt_of_le_of_lt (polymath8bCeiling_mono hd hle) polymath8bCeiling_four_lt_two

lemma polymath8bCeiling_fifty_lt_four : polymath8bCeiling 50 < 4 := by
  unfold polymath8bCeiling
  have hlog50 : Real.log (50 : ℝ) = Real.log 2 + Real.log 5 + Real.log 5 := by
    have h50 : (50 : ℝ) = 2 * 5 * 5 := by norm_num
    rw [h50, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  norm_num
  rw [hlog50]
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

lemma four_lt_polymath8bCeiling_fifty_one : 4 < polymath8bCeiling 51 := by
  unfold polymath8bCeiling
  have he4_lt : Real.exp 4 < (2.7182818286 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
  have hlog_bound : 5 - Real.exp 4 / 51 ≤ Real.log 51 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 4) (by norm_num : (0 : ℝ) < 51))
    rw [Real.log_div (Real.exp_pos 4).ne' (by norm_num), Real.log_exp] at h
    linarith
  norm_num
  linarith

/-- **Exact Bombieri–Vinogradov Phase Transition (`d ≤ 50`, covering `H(49) = 240` and `H(50) = 246`)**:
for `d ≥ 2`, `polymath8bCeiling d < 4 ↔ d ≤ 50`. -/
theorem polymath8bCeiling_lt_four_iff {d : ℕ} (hd : 2 ≤ d) :
    polymath8bCeiling d < 4 ↔ d ≤ 50 := by
  constructor
  · intro hlt
    by_contra hgt
    have h51 : 51 ≤ d := by omega
    have hge := polymath8bCeiling_mono (by decide : 2 ≤ 51) h51
    linarith [four_lt_polymath8bCeiling_fifty_one]
  · intro hle
    exact lt_of_le_of_lt (polymath8bCeiling_mono hd hle) polymath8bCeiling_fifty_lt_four

lemma polymath8bCeiling_2972_lt_eight : polymath8bCeiling 2972 < 8 := by
  unfold polymath8bCeiling
  have he8_gt : (2.7182818283 : ℝ) ^ 8 < Real.exp 8 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide)
  have hdiv_lt : (2972 : ℝ) / Real.exp 8 < 2972 / (2.7182818283 : ℝ) ^ 8 :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) he8_gt
  have hlog_le : Real.log 2972 ≤ 7 + (2972 : ℝ) / Real.exp 8 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2972) (Real.exp_pos 8))
    rw [Real.log_div (by norm_num) (Real.exp_pos 8).ne', Real.log_exp] at h
    linarith
  norm_num
  linarith

lemma eight_lt_polymath8bCeiling_2973 : 8 < polymath8bCeiling 2973 := by
  unfold polymath8bCeiling
  have he8_lt : Real.exp 8 < (2.7182818286 : ℝ) ^ 8 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
  have hlog_ge : 9 - Real.exp 8 / 2973 ≤ Real.log 2973 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 8) (by norm_num : (0 : ℝ) < 2973))
    rw [Real.log_div (Real.exp_pos 8).ne' (by norm_num), Real.log_exp] at h
    linarith
  norm_num
  linarith

/-- **Exact Bombieri–Vinogradov `3`-Prime Phase Transition (`d ≤ 2972`)**:
for `d ≥ 2`, `polymath8bCeiling d < 8 ↔ d ≤ 2972`. -/
theorem polymath8bCeiling_lt_eight_iff {d : ℕ} (hd : 2 ≤ d) :
    polymath8bCeiling d < 8 ↔ d ≤ 2972 := by
  constructor
  · intro hlt
    by_contra hgt
    have h2973 : 2973 ≤ d := by omega
    have hge := polymath8bCeiling_mono (by decide : 2 ≤ 2973) h2973
    linarith [eight_lt_polymath8bCeiling_2973]
  · intro hle
    exact lt_of_le_of_lt (polymath8bCeiling_mono hd hle) polymath8bCeiling_2972_lt_eight

/-! ## Section 5: End-to-end Maynard–Tao sieve ratio barrier corollaries -/

/-- **Twin-Prime Dimension (`d = 2`) Barrier**:
for every continuous `F : (Fin 2 → ℝ) → ℝ` with `0 < I_2(F)` and every distribution level
`ϑ ∈ (0, 1]` (including full Elliott–Halberstam `ϑ = 1`),
`M_2(F) < 7 / 5 < 2 / ϑ`. -/
theorem maynardTao_k2_twin_prime_barrier {F : (Fin 2 → ℝ) → ℝ} (hF : Continuous F)
    (hI : 0 < maynardTaoI 2 F) {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ_le : ϑ ≤ 1) :
    maynardTaoRatio F < 7 / 5 ∧ (7 / 5 : ℝ) < 2 / ϑ := by
  have hle := maynardTaoRatio_le_polymath8bCeiling (k := 1) (by decide) hF hI
  have h1 : maynardTaoRatio F < 7 / 5 := lt_of_le_of_lt hle polymath8bCeiling_two_lt
  have h2 : (2 : ℝ) ≤ 2 / ϑ := by
    rw [le_div_iff₀ hϑ_pos]
    linarith
  exact ⟨h1, by linarith⟩

/-- **Elliott–Halberstam (`ϑ ≤ 1`) Barrier for All Dimensions `2 ≤ d ≤ 4`**:
for `k ∈ {1, 2, 3}` (`d = k + 1 ∈ {2, 3, 4}`), every continuous `F` with `0 < I_{k+1}(F)` and
every `ϑ ∈ (0, 1]` satisfies `M_{k+1}(F) < 2 / ϑ`. -/
theorem maynardTao_eh_barrier_le_four {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Continuous F) (hI : 0 < maynardTaoI (k + 1) F)
    {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ_le : ϑ ≤ 1) :
    maynardTaoRatio F < 2 / ϑ := by
  have hceil := maynardTaoRatio_le_polymath8bCeiling hk1 hF hI
  have hlt2 : polymath8bCeiling (k + 1) < 2 :=
    (polymath8bCeiling_lt_two_iff (by omega)).mpr (by omega)
  have h2 : (2 : ℝ) ≤ 2 / ϑ := by
    rw [le_div_iff₀ hϑ_pos]
    linarith
  linarith

/-- **Bombieri–Vinogradov (`ϑ ≤ 1/2`) Standard-Simplex Barrier up to Dimension `50`**:
for every `1 ≤ k ≤ 49` (`2 ≤ d = k + 1 ≤ 50`, covering both `d = 49`, `H(49) = 240` and
`d = 50`, `H(50) = 246`), every continuous `F` with `0 < I_{k+1}(F)` and every `ϑ ∈ (0, 1/2]`
satisfies `M_{k+1}(F) < 2 / ϑ`. -/
theorem maynardTao_bv_barrier_le_fifty {k : ℕ} (hk1 : 1 ≤ k) (hk49 : k ≤ 49)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Continuous F) (hI : 0 < maynardTaoI (k + 1) F)
    {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ_le : ϑ ≤ 1 / 2) :
    maynardTaoRatio F < 2 / ϑ := by
  have hceil := maynardTaoRatio_le_polymath8bCeiling hk1 hF hI
  have hlt4 : polymath8bCeiling (k + 1) < 4 :=
    (polymath8bCeiling_lt_four_iff (by omega)).mpr (by omega)
  have h4 : (4 : ℝ) ≤ 2 / ϑ := by
    rw [le_div_iff₀ hϑ_pos]
    linarith
  linarith

/-- **Bombieri–Vinogradov (`ϑ ≤ 1/2`) `3`-Prime Standard-Simplex Barrier up to Dimension `2972`**:
for every `1 ≤ k ≤ 2971` (`2 ≤ d = k + 1 ≤ 2972`), every continuous `F` with `0 < I_{k+1}(F)` and
every `ϑ ∈ (0, 1/2]` satisfies `M_{k+1}(F) < 4 / ϑ` (the `m = 3` simultaneous-prime threshold
`(2m - 2) / ϑ`). -/
theorem maynardTao_bv_three_primes_barrier_le_2972 {k : ℕ} (hk1 : 1 ≤ k) (hk2971 : k ≤ 2971)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Continuous F) (hI : 0 < maynardTaoI (k + 1) F)
    {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ_le : ϑ ≤ 1 / 2) :
    maynardTaoRatio F < 4 / ϑ := by
  have hceil := maynardTaoRatio_le_polymath8bCeiling hk1 hF hI
  have hlt8 : polymath8bCeiling (k + 1) < 8 :=
    (polymath8bCeiling_lt_eight_iff (by omega)).mpr (by omega)
  have h8 : (8 : ℝ) ≤ 4 / ϑ := by
    rw [le_div_iff₀ hϑ_pos]
    linarith
  linarith

end TruthMines.TwinPrimeSieveAndParityBarriers
