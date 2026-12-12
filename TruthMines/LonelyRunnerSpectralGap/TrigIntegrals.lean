import TruthMines.LonelyRunnerSpectralGap.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

/-!
# Trigonometric Product Expansions, Measure Bridge, and Asymmetric Spectral-Gap Minorants

Real-valued Fourier-cosine expansions on `{-1, 0, 1}^m` and `[0, 1]` orbit integral identities
underlying both the Fejér/Chebyshev fastest-runner weight-elimination theorems and the all-`k`
supercritical Riesz-weight surplus bounds:

* `integral_cos_two_pi_int_mul`: orthogonality `∫ t in 0..1, cos(2π n t) = if n = 0 then 1 else 0`
  for `n : ℤ`.
* `integral_le_mul_volume_goodTimesOpen` and `le_volume_goodTimesOpen_of_minorant`: Lebesgue
  measure bridge from `[0, 1]` interval integrals of continuous minorants to
  `(volume (goodTimesOpen v δ)).toReal`.
* `prod_half_one_add_mul_cos`, `prod_sin_sq_pi`, `rieszPoly_eq_sum_cos`: exact real-cosine
  expansion on `Fin m → Fin 3` without complex-exponential overhead.
* `integral_signedCosSum_mul_high_mode_eq_zero`: vanishing of `[0, 1]` orbit integrals against
  fastest-runner harmonics `|r| ≥ m` via `fastest_runner_spectral_gap`.
* `asymmetricMinorant_nonpos_of_exists_distInt_le` and `integral_asymmetricMinorant_ge`: master
  pointwise and `[0, 1]`-mean bounds for asymmetric fastest-runner trigonometric minorants.
-/

namespace TruthMines.LonelyRunnerSpectralGap

open scoped BigOperators
open MeasureTheory Set

/-! ### `[0, 1]` cosine orthogonality and Lebesgue measure bridge -/

lemma integral_cos_two_pi_int_mul (n : ℤ) :
    (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * t)) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte]
    let ω : ℝ := 2 * Real.pi * (n : ℝ)
    have hω_ne : ω ≠ 0 := by
      dsimp [ω]
      refine mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
      exact_mod_cast hn
    let F : ℝ → ℝ := fun t ↦ Real.sin (ω * t) / ω
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (ω * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
        h1.sin
      have h3 : HasDerivAt F ((Real.cos (ω * t) * ω) / ω) t := h2.div_const ω
      rwa [mul_div_cancel_right₀ _ hω_ne] at h3
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (ω * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    dsimp only [ω, F] at hftc ⊢
    rw [hftc]
    have hsin1 : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
      have harg : 2 * Real.pi * (n : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [harg]
      exact Real.sin_int_mul_pi (2 * n)
    simp [hsin1]

/-- Master Lebesgue measure bridge: if a continuous function `Ψ` is bounded above on `[0, 1)` by
`M` times the indicator of `goodTimesOpen v δ`, then `∫ t in 0..1, Ψ t ≤ M * |goodTimesOpen v δ|`. -/
lemma integral_le_mul_volume_goodTimesOpen {k : ℕ} {v : Fin k → ℤ} {δ : Fin k → ℝ}
    {Ψ : ℝ → ℝ} {M : ℝ} (hΨ_cont : Continuous Ψ)
    (hle : ∀ t ∈ Set.Ico (0 : ℝ) 1, Ψ t ≤ (goodTimesOpen v δ).indicator (fun _ ↦ M) t) :
    (∫ t in (0 : ℝ)..1, Ψ t) ≤ M * (volume (goodTimesOpen v δ)).toReal := by
  have h_eq_Ico : (∫ t in (0 : ℝ)..1, Ψ t) = ∫ t in Set.Ico (0 : ℝ) 1, Ψ t := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ico_eq_integral_Ioo]
  rw [h_eq_Ico]
  have hint_Ψ : IntegrableOn Ψ (Set.Ico (0 : ℝ) 1) :=
    hΨ_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hint_ind :
      IntegrableOn ((goodTimesOpen v δ).indicator (fun _ ↦ M)) (Set.Ico (0 : ℝ) 1) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ico (0 : ℝ) 1) :=
      integrableOn_const (hs := measure_Ico_lt_top.ne)
    exact Integrable.indicator hconst (measurableSet_goodTimesOpen v δ)
  have hmono :
      (∫ t in Set.Ico (0 : ℝ) 1, Ψ t) ≤
        ∫ t in Set.Ico (0 : ℝ) 1, (goodTimesOpen v δ).indicator (fun _ ↦ M) t :=
    MeasureTheory.setIntegral_mono_on hint_Ψ hint_ind measurableSet_Ico hle
  have hind_eq :
      (∫ t in Set.Ico (0 : ℝ) 1, (goodTimesOpen v δ).indicator (fun _ ↦ M) t) =
        M * (volume (goodTimesOpen v δ)).toReal := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ico]
    have hcollapse :
        (Set.Ico (0 : ℝ) 1).indicator ((goodTimesOpen v δ).indicator (fun _ ↦ M)) =
          (goodTimesOpen v δ).indicator (fun _ ↦ M) := by
      rw [Set.indicator_indicator, Set.inter_eq_right.mpr (goodTimesOpen_subset_Ico v δ)]
    rw [hcollapse, MeasureTheory.integral_indicator_const M (measurableSet_goodTimesOpen v δ),
      Measure.real_def, smul_eq_mul, mul_comm]
  linarith

lemma le_volume_goodTimesOpen_of_minorant {k : ℕ} {v : Fin k → ℤ} {δ : Fin k → ℝ}
    {Ψ : ℝ → ℝ} {M : ℝ} (hΨ_cont : Continuous Ψ)
    (hΨ_upper : ∀ t ∈ Set.Ico (0 : ℝ) 1, Ψ t ≤ M)
    (hΨ_bad : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∃ i : Fin k, distInt (t * (v i : ℝ)) ≤ δ i) → Ψ t ≤ 0) :
    (∫ t in (0 : ℝ)..1, Ψ t) ≤ M * (volume (goodTimesOpen v δ)).toReal := by
  apply integral_le_mul_volume_goodTimesOpen hΨ_cont
  intro t ht
  by_cases hgood : t ∈ goodTimesOpen v δ
  · rw [Set.indicator_of_mem hgood]
    exact hΨ_upper t ht
  · rw [Set.indicator_of_notMem hgood]
    have hbad : ∃ i : Fin k, distInt (t * (v i : ℝ)) ≤ δ i := by
      by_contra hnbad
      refine hgood ⟨ht, fun i ↦ lt_of_not_ge fun hle ↦ hnbad ⟨i, hle⟩⟩
    exact hΨ_bad t ht hbad

/-! ### Signed cube parametrization `Fin m → Fin 3` and cosine product expansion -/

/-- Bijection from `Fin 3` onto `{-1, 0, 1} ⊂ ℤ` with `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def signVal : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- Signed vector `Fin m → ℤ` associated to `ε : Fin m → Fin 3`. -/
def signVec {m : ℕ} (ε : Fin m → Fin 3) : Fin m → ℤ :=
  fun j ↦ signVal (ε j)

@[simp] lemma signVal_zero : signVal 0 = 0 := rfl
@[simp] lemma signVal_one : signVal 1 = 1 := rfl
@[simp] lemma signVal_two : signVal 2 = -1 := rfl

lemma signVal_eq_zero_iff (a : Fin 3) : signVal a = 0 ↔ a = 0 := by
  fin_cases a <;> decide

lemma signVal_injective : Function.Injective signVal := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [signVal] at h ⊢

lemma isSignedVec_signVec {m : ℕ} (ε : Fin m → Fin 3) : IsSignedVec (signVec ε) := by
  intro j
  dsimp [signVec]
  generalize ε j = a
  fin_cases a <;> simp [signVal]

@[simp]
lemma signVec_zero (m : ℕ) : signVec (0 : Fin m → Fin 3) = 0 := by
  ext j
  rfl

lemma signVec_injective (m : ℕ) : Function.Injective (@signVec m) := by
  intro ε₁ ε₂ h
  funext j
  exact signVal_injective (congr_fun h j)

lemma signVec_ne_zero_iff {m : ℕ} (ε : Fin m → Fin 3) : signVec ε ≠ 0 ↔ ε ≠ 0 := by
  rw [← signVec_zero m]
  exact (signVec_injective m).ne_iff

lemma signedSupport_signVec_zero (m : ℕ) :
    signedSupport (signVec (0 : Fin m → Fin 3)) = ∅ := by
  ext j
  simp [signedSupport, signVec_zero]

lemma signedSupport_snoc_zero {m : ℕ} (ε : Fin m → Fin 3) :
    signedSupport (signVec (Fin.snoc ε (0 : Fin 3))) =
      (signedSupport (signVec ε)).map Fin.castSuccEmb := by
  ext i
  simp only [signedSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castSuccEmb_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [signVec, signVal]
  · simp only [signVec, Fin.snoc_castSucc]
    constructor
    · intro hj
      exact ⟨j, hj, rfl⟩
    · rintro ⟨x, hx, hxj⟩
      rw [← Fin.castSucc_inj.mp hxj]
      exact hx

lemma signedSupport_snoc_ne_zero {m : ℕ} (ε : Fin m → Fin 3) {a : Fin 3} (ha : a ≠ 0) :
    signedSupport (signVec (Fin.snoc ε a)) =
      insert (Fin.last m) ((signedSupport (signVec ε)).map Fin.castSuccEmb) := by
  have hsa : signVal a ≠ 0 := mt (signVal_eq_zero_iff a).mp ha
  ext i
  simp only [signedSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_map, Fin.castSuccEmb_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [signVec, hsa]
  · simp only [signVec, Fin.snoc_castSucc, Fin.castSucc_ne_last, false_or]
    constructor
    · intro hj
      exact ⟨j, hj, rfl⟩
    · rintro ⟨x, hx, hxj⟩
      rw [← Fin.castSucc_inj.mp hxj]
      exact hx

lemma last_notMem_map_castSucc {m : ℕ} (s : Finset (Fin m)) :
    Fin.last m ∉ s.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro j _
  exact Fin.castSucc_ne_last j

/-- Generalized real-cosine product formula on `Fin m`:
`∏ j, (1 + σ_j cos(2π x_j)) / 2 = 2^{-m} ∑_{ε : Fin m → Fin 3} (∏_{j ∈ supp(ε)} σ_j / 2) cos(2π ε · x)`. -/
theorem prod_half_one_add_mul_cos {m : ℕ} (σ x : Fin m → ℝ) :
    (∏ j : Fin m, ((1 + σ j * Real.cos (2 * Real.pi * x j)) / 2)) =
      (2 : ℝ)⁻¹ ^ m * ∑ ε : Fin m → Fin 3,
        (∏ j ∈ signedSupport (signVec ε), (σ j / 2)) *
          Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x j) := by
  induction m with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Fin 3)) = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ 0, fun ε _ ↦ Subsingleton.elim ε 0⟩
    rw [huniq, Finset.sum_singleton, signedSupport_signVec_zero]
    simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    let σ' : Fin m → ℝ := fun j ↦ σ (Fin.castSucc j)
    let x' : Fin m → ℝ := fun j ↦ x (Fin.castSucc j)
    rw [ih σ' x']
    rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin 3)).sum_comp, Fintype.sum_prod_type]
    rw [Fin.sum_univ_three]
    have hpow : (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ m * (1 / 2 : ℝ) := by
      rw [pow_succ]
      ring
    rw [hpow]
    have hsplit :
        ((2 : ℝ)⁻¹ ^ m * ∑ ε : Fin m → Fin 3,
          (∏ j ∈ signedSupport (signVec ε), (σ' j / 2)) *
            Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x' j)) *
          ((1 + σ (Fin.last m) * Real.cos (2 * Real.pi * x (Fin.last m))) / 2) =
        (2 : ℝ)⁻¹ ^ m * (1 / 2 : ℝ) * ∑ ε : Fin m → Fin 3,
          (∏ j ∈ signedSupport (signVec ε), (σ' j / 2)) *
            (Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x' j) *
              (1 + σ (Fin.last m) * Real.cos (2 * Real.pi * x (Fin.last m)))) := by
      have hfactor :
          ((2 : ℝ)⁻¹ ^ m * ∑ ε : Fin m → Fin 3,
            (∏ j ∈ signedSupport (signVec ε), (σ' j / 2)) *
              Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x' j)) *
            ((1 + σ (Fin.last m) * Real.cos (2 * Real.pi * x (Fin.last m))) / 2) =
          (2 : ℝ)⁻¹ ^ m * (1 / 2 : ℝ) *
            ((∑ ε : Fin m → Fin 3,
              (∏ j ∈ signedSupport (signVec ε), (σ' j / 2)) *
                Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x' j)) *
              (1 + σ (Fin.last m) * Real.cos (2 * Real.pi * x (Fin.last m)))) := by
        ring
      rw [hfactor]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ε _ ↦ by ring
    rw [hsplit]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    dsimp only [Fin.snocEquiv]
    simp only [Equiv.coe_fn_mk]
    let P : ℝ := ∏ j ∈ signedSupport (signVec ε), (σ' j / 2)
    let A : ℝ := 2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x' j
    let B : ℝ := 2 * Real.pi * x (Fin.last m)
    have hP0 : (∏ j ∈ signedSupport (signVec (Fin.snoc ε 0)), (σ j / 2)) = P := by
      rw [signedSupport_snoc_zero, Finset.prod_map]
      rfl
    have hP1 :
        (∏ j ∈ signedSupport (signVec (Fin.snoc ε 1)), (σ j / 2)) =
          P * (σ (Fin.last m) / 2) := by
      rw [signedSupport_snoc_ne_zero ε (by decide),
        Finset.prod_insert (last_notMem_map_castSucc _), Finset.prod_map]
      dsimp [P, σ']
      ring
    have hP2 :
        (∏ j ∈ signedSupport (signVec (Fin.snoc ε 2)), (σ j / 2)) =
          P * (σ (Fin.last m) / 2) := by
      rw [signedSupport_snoc_ne_zero ε (by decide),
        Finset.prod_insert (last_notMem_map_castSucc _), Finset.prod_map]
      dsimp [P, σ']
      ring
    have harg0 :
        2 * Real.pi * (∑ j : Fin (m + 1), (signVec (Fin.snoc ε 0) j : ℝ) * x j) = A := by
      rw [Fin.sum_univ_castSucc]
      simp [A, x', signVec, signVal]
    have harg1 :
        2 * Real.pi * (∑ j : Fin (m + 1), (signVec (Fin.snoc ε 1) j : ℝ) * x j) = A + B := by
      rw [Fin.sum_univ_castSucc]
      simp only [signVec, Fin.snoc_castSucc, Fin.snoc_last, signVal_one, Int.cast_one, one_mul]
      dsimp [A, B, x', signVec]
      ring
    have harg2 :
        2 * Real.pi * (∑ j : Fin (m + 1), (signVec (Fin.snoc ε 2) j : ℝ) * x j) = A - B := by
      rw [Fin.sum_univ_castSucc]
      simp only [signVec, Fin.snoc_castSucc, Fin.snoc_last, signVal_two, Int.cast_neg, Int.cast_one]
      dsimp [A, B, x', signVec]
      ring
    rw [hP0, hP1, hP2, harg0, harg1, harg2]
    change P * (Real.cos A * (1 + σ (Fin.last m) * Real.cos B)) =
      P * Real.cos A + P * (σ (Fin.last m) / 2) * Real.cos (A + B) +
        P * (σ (Fin.last m) / 2) * Real.cos (A - B)
    rw [Real.cos_add, Real.cos_sub]
    ring

lemma sin_sq_pi_eq_half_sub_cos (y : ℝ) :
    Real.sin (Real.pi * y) ^ 2 = (1 + (-1 : ℝ) * Real.cos (2 * Real.pi * y)) / 2 := by
  have harg : 2 * Real.pi * y = 2 * (Real.pi * y) := by ring
  rw [harg, Real.cos_two_mul]
  linear_combination Real.sin_sq_add_cos_sq (Real.pi * y)

lemma cos_sq_pi_eq_half_add_cos (y : ℝ) :
    Real.cos (Real.pi * y) ^ 2 = (1 + (1 : ℝ) * Real.cos (2 * Real.pi * y)) / 2 := by
  have harg : 2 * Real.pi * y = 2 * (Real.pi * y) := by ring
  rw [harg, Real.cos_two_mul]
  ring

theorem prod_sin_sq_pi {m : ℕ} (x : Fin m → ℝ) :
    (∏ j : Fin m, Real.sin (Real.pi * x j) ^ 2) =
      (2 : ℝ)⁻¹ ^ m * ∑ ε : Fin m → Fin 3,
        (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card *
          Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x j) := by
  have hrewrite :
      (∏ j : Fin m, Real.sin (Real.pi * x j) ^ 2) =
        ∏ j : Fin m, ((1 + (-1 : ℝ) * Real.cos (2 * Real.pi * x j)) / 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ sin_sq_pi_eq_half_sub_cos (x j)
  rw [hrewrite, prod_half_one_add_mul_cos]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  congr 1
  simp [Finset.prod_const, neg_div]

theorem cos_sq_mul_prod_sin_sq_erase {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    Real.cos (Real.pi * x i) ^ 2 *
        (∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x j) ^ 2) =
      (2 : ℝ)⁻¹ ^ m * ∑ ε : Fin m → Fin 3,
        (if i ∈ signedSupport (signVec ε) then
          -((-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card)
        else
          (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card) *
          Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x j) := by
  let σ : Fin m → ℝ := fun j ↦ if j = i then 1 else -1
  have hlhs :
      Real.cos (Real.pi * x i) ^ 2 *
          (∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x j) ^ 2) =
        ∏ j : Fin m, ((1 + σ j * Real.cos (2 * Real.pi * x j)) / 2) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ (1 + σ j * Real.cos (2 * Real.pi * x j)) / 2) (Finset.mem_univ i)]
    congr 1
    · simp [σ, cos_sq_pi_eq_half_add_cos]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [σ, hne, sin_sq_pi_eq_half_sub_cos]
  rw [hlhs, prod_half_one_add_mul_cos]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  congr 1
  by_cases hi : i ∈ signedSupport (signVec ε)
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase _ _ hi]
    have hrest :
        (∏ j ∈ (signedSupport (signVec ε)).erase i, (σ j / 2)) =
          (-1 / 2 : ℝ) ^ ((signedSupport (signVec ε)).erase i).card := by
      have hcongr :
          (∏ j ∈ (signedSupport (signVec ε)).erase i, (σ j / 2)) =
            ∏ _j ∈ (signedSupport (signVec ε)).erase i, (-1 / 2 : ℝ) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [σ, hne, neg_div]
      rw [hcongr, Finset.prod_const]
    rw [hrest]
    have hcard : ((signedSupport (signVec ε)).erase i).card + 1 =
        (signedSupport (signVec ε)).card := Finset.card_erase_add_one hi
    have hσi : σ i / 2 = -(-1 / 2 : ℝ) := by simp [σ]; norm_num
    rw [hσi, ← hcard, pow_succ]
    ring
  · simp only [hi, ↓reduceIte]
    have hcongr :
        (∏ j ∈ signedSupport (signVec ε), (σ j / 2)) =
          ∏ _j ∈ signedSupport (signVec ε), (-1 / 2 : ℝ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := fun heq ↦ hi (heq ▸ hj)
      simp [σ, hne, neg_div]
    rw [hcongr, Finset.prod_const]

/-- Weighted Riesz-type trigonometric polynomial `Φ_w(x)` supported on `{-1, 0, 1}^m`. -/
noncomputable def rieszPoly {m : ℕ} (w x : Fin m → ℝ) : ℝ :=
  (∏ j : Fin m, Real.sin (Real.pi * x j) ^ 2) -
    ∑ i : Fin m, w i *
      (Real.cos (Real.pi * x i) ^ 2 * ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x j) ^ 2)

/-- Exact real-cosine Fourier expansion of `rieszPoly w x` (cf. Yi–Gill–Kim–Bu Lemma 16.2). -/
theorem rieszPoly_eq_sum_cos {m : ℕ} (w x : Fin m → ℝ) :
    rieszPoly w x =
      (2 : ℝ)⁻¹ ^ m * ∑ ε : Fin m → Fin 3,
        (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card *
          (1 - ∑ i : Fin m,
            if i ∈ signedSupport (signVec ε) then -(w i) else w i) *
          Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x j) := by
  unfold rieszPoly
  rw [prod_sin_sq_pi]
  have hsum :
      (∑ i : Fin m, w i *
        (Real.cos (Real.pi * x i) ^ 2 *
          ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x j) ^ 2)) =
      (2 : ℝ)⁻¹ ^ m * ∑ ε : Fin m → Fin 3,
        ((-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card *
          (∑ i : Fin m, if i ∈ signedSupport (signVec ε) then -(w i) else w i)) *
          Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x j) := by
    trans (∑ i : Fin m, (2 : ℝ)⁻¹ ^ m * ∑ ε : Fin m → Fin 3,
      (w i * (if i ∈ signedSupport (signVec ε) then
        -((-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card)
      else
        (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card) *
        Real.cos (2 * Real.pi * ∑ j : Fin m, (signVec ε j : ℝ) * x j)))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cos_sq_mul_prod_sin_sq_erase, ← mul_assoc, mul_comm (w i) ((2 : ℝ)⁻¹ ^ m), mul_assoc,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ε _ ↦ by ring
    · rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ signedSupport (signVec ε)
      · simp [hi]; ring
      · simp [hi]; ring
  rw [hsum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ by ring

lemma sum_signed_weights_eq {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) :
    (∑ i : Fin m, if i ∈ S then -(w i) else w i) =
      (∑ i : Fin m, w i) - 2 * (∑ i ∈ S, w i) := by
  have hsplit :
      (∑ i : Fin m, if i ∈ S then -(w i) else w i) + 2 * (∑ i ∈ S, w i) =
        ∑ i : Fin m, w i := by
    have h2 : 2 * (∑ i ∈ S, w i) = ∑ i : Fin m, if i ∈ S then 2 * w i else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      simp
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp [hi]; ring
    · simp [hi]
  linarith

/-! ### Fastest-runner spectral-gap orthogonality and asymmetric minorants -/

/-- Any linear combination of `cos(2π t ∑_{j < m} ε_j v_j)` over `ε : Fin m → Fin 3` is orthogonal
on `[0, 1]` to `cos(2π r t v_m)` whenever `1 ≤ m`, `IsPositiveStrictMono v`, and `|r| ≥ m`. -/
theorem integral_signedCosSum_mul_high_mode_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v)
    (c : (Fin m → Fin 3) → ℝ) {r : ℤ} (hr : (m : ℤ) ≤ |r|) :
    (∫ t in (0 : ℝ)..1,
      (∑ ε : Fin m → Fin 3,
        c ε * Real.cos (2 * Real.pi *
          ∑ j : Fin m, (signVec ε j : ℝ) * (t * (v (Fin.castSucc j) : ℝ)))) *
        Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) = 0 := by
  have hrewrite :
      (fun t : ℝ ↦
        (∑ ε : Fin m → Fin 3,
          c ε * Real.cos (2 * Real.pi *
            ∑ j : Fin m, (signVec ε j : ℝ) * (t * (v (Fin.castSucc j) : ℝ)))) *
          Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) =
      fun t : ℝ ↦ ∑ ε : Fin m → Fin 3,
        (c ε / 2) *
          (Real.cos (2 * Real.pi *
              (((∑ j : Fin m, signVec ε j * v (Fin.castSucc j)) + r * v (Fin.last m) : ℤ) : ℝ) * t) +
           Real.cos (2 * Real.pi *
              (((∑ j : Fin m, signVec ε j * v (Fin.castSucc j)) + (-r) * v (Fin.last m) : ℤ) : ℝ) * t)) := by
    ext t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    let A : ℝ := 2 * Real.pi * ((∑ j : Fin m, signVec ε j * v (Fin.castSucc j) : ℤ) : ℝ) * t
    let B : ℝ := 2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ))
    have hA :
        2 * Real.pi * (∑ j : Fin m, (signVec ε j : ℝ) * (t * (v (Fin.castSucc j) : ℝ))) = A := by
      dsimp [A]
      push_cast
      rw [mul_assoc (2 * Real.pi), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hApB :
        2 * Real.pi *
          (((∑ j : Fin m, signVec ε j * v (Fin.castSucc j)) + r * v (Fin.last m) : ℤ) : ℝ) * t =
        A + B := by
      dsimp [A, B]
      push_cast
      ring
    have hAmB :
        2 * Real.pi *
          (((∑ j : Fin m, signVec ε j * v (Fin.castSucc j)) + (-r) * v (Fin.last m) : ℤ) : ℝ) * t =
        A - B := by
      dsimp [A, B]
      push_cast
      ring
    rw [hA, hApB, hAmB, Real.cos_add, Real.cos_sub]
    ring
  rw [hrewrite, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro ε _
    have hε_abs : ∀ j : Fin m, |signVec ε j| ≤ 1 :=
      abs_le_one_of_isSignedVec (isSignedVec_signVec ε)
    have hne_pos :
        (∑ j : Fin m, signVec ε j * v (Fin.castSucc j)) + r * v (Fin.last m) ≠ 0 :=
      fastest_runner_spectral_gap hm hv hε_abs hr
    have hne_neg :
        (∑ j : Fin m, signVec ε j * v (Fin.castSucc j)) + (-r) * v (Fin.last m) ≠ 0 :=
      fastest_runner_spectral_gap hm hv hε_abs (by simpa only [abs_neg] using hr)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · rw [integral_cos_two_pi_int_mul, integral_cos_two_pi_int_mul]
      simp only [hne_pos, hne_neg, ↓reduceIte]; ring
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  · intro ε _
    exact (continuous_const.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
       (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1

/-- Asymmetric fastest-runner minorant on `Fin (m + 1)`:
`Ψ(x) = (∏_{j < m} sin²(π x_j)) (h(x_m) - ε₀) - (∑_{i < m} w_i cos²(π x_i) ∏_{j ≠ i} sin²(π x_j)) h(x_m)`. -/
noncomputable def asymmetricMinorant {m : ℕ} (w : Fin m → ℝ) (h : ℝ → ℝ) (ε₀ : ℝ)
    (x : Fin (m + 1) → ℝ) : ℝ :=
  (∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) * (h (x (Fin.last m)) - ε₀) -
    (∑ i : Fin m, w i *
      (Real.cos (Real.pi * x (Fin.castSucc i)) ^ 2 *
        ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2)) *
      h (x (Fin.last m))

lemma continuous_asymmetricMinorant {m : ℕ} (w : Fin m → ℝ) {h : ℝ → ℝ} (hh : Continuous h)
    (ε₀ : ℝ) (v : Fin (m + 1) → ℤ) :
    Continuous (fun t : ℝ ↦ asymmetricMinorant w h ε₀ (fun i ↦ t * (v i : ℝ))) := by
  unfold asymmetricMinorant
  have hsin : ∀ j : Fin m,
      Continuous (fun t : ℝ ↦ Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) :=
    fun j ↦ ((Real.continuous_sin.comp
      (continuous_const.mul (continuous_id.mul continuous_const))).pow 2)
  have hcos : ∀ i : Fin m,
      Continuous (fun t : ℝ ↦ Real.cos (Real.pi * (t * (v (Fin.castSucc i) : ℝ))) ^ 2) :=
    fun i ↦ ((Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.mul continuous_const))).pow 2)
  have hlast : Continuous (fun t : ℝ ↦ h (t * (v (Fin.last m) : ℝ))) :=
    hh.comp (continuous_id.mul continuous_const)
  refine Continuous.sub ?_ ?_
  · exact (continuous_finsetProd Finset.univ fun j _ ↦ hsin j).mul (hlast.sub continuous_const)
  · refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).mul hlast
    exact continuous_const.mul ((hcos i).mul
      (continuous_finsetProd (Finset.univ.erase i) fun j _ ↦ hsin j))

lemma prod_sin_sq_le_one {m : ℕ} (f : Fin m → ℝ) :
    (∏ j : Fin m, Real.sin (f j) ^ 2) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    nlinarith [ih (fun j ↦ f (Fin.castSucc j)), sq_nonneg (Real.sin (f (Fin.last m))), Real.sin_sq_le_one (f (Fin.last m))]

lemma asymmetricMinorant_le_upper {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {h : ℝ → ℝ} (hh_nn : ∀ y, 0 ≤ h y) {M : ℝ} (hh_le : ∀ y, h y ≤ M)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hM_ge : ε₀ ≤ M) (x : Fin (m + 1) → ℝ) :
    asymmetricMinorant w h ε₀ x ≤ M := by
  unfold asymmetricMinorant
  have hprod_nn : 0 ≤ ∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2 :=
    Finset.prod_nonneg fun j _ ↦ sq_nonneg _
  have hprod_le : (∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) ≤ 1 :=
    prod_sin_sq_le_one (fun j ↦ Real.pi * x (Fin.castSucc j))
  have hsum_nn :
      0 ≤ (∑ i : Fin m, w i *
        (Real.cos (Real.pi * x (Fin.castSucc i)) ^ 2 *
          ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2)) *
        h (x (Fin.last m)) := by
    refine mul_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (hh_nn _)
    exact mul_nonneg (hw i) (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ sq_nonneg _))
  have hfirst :
      (∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) * (h (x (Fin.last m)) - ε₀) ≤ M := by
    by_cases hsub : h (x (Fin.last m)) - ε₀ ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hprod_nn hsub) (le_trans hε₀ hM_ge)
    · have hsub' : 0 < h (x (Fin.last m)) - ε₀ := not_le.mp hsub
      calc
        (∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) * (h (x (Fin.last m)) - ε₀)
          ≤ 1 * (h (x (Fin.last m)) - ε₀) :=
            mul_le_mul_of_nonneg_right hprod_le (le_of_lt hsub')
        _ = h (x (Fin.last m)) - ε₀ := one_mul _
        _ ≤ M := by linarith [hh_le (x (Fin.last m))]
  linarith

/-- Pointwise nonpositivity of `asymmetricMinorant` outside the open good-times box. -/
lemma asymmetricMinorant_nonpos_of_exists_distInt_le {m : ℕ} {δ : Fin (m + 1) → ℝ}
    (hδ_lt : ∀ j : Fin m, δ (Fin.castSucc j) < 1 / 2)
    {h : ℝ → ℝ} (hh_nn : ∀ y, 0 ≤ h y) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hh_small : ∀ y, distInt y ≤ δ (Fin.last m) → h y ≤ ε₀)
    (x : Fin (m + 1) → ℝ) (hbad : ∃ i : Fin (m + 1), distInt (x i) ≤ δ i) :
    asymmetricMinorant (fun j ↦ Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2) h ε₀ x ≤ 0 := by
  unfold asymmetricMinorant
  let w : Fin m → ℝ := fun j ↦ Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2
  have hw_nn : ∀ j : Fin m, 0 ≤ w j := fun j ↦ sq_nonneg _
  have hprod_nn : 0 ≤ ∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2 :=
    Finset.prod_nonneg fun j _ ↦ sq_nonneg _
  have hsum_nn :
      0 ≤ ∑ i : Fin m, w i *
        (Real.cos (Real.pi * x (Fin.castSucc i)) ^ 2 *
          ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw_nn i) (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ sq_nonneg _))
  rcases hbad with ⟨i, hi⟩
  refine Fin.lastCases (fun hlast ↦ ?_) (fun i₀ hi₀ ↦ ?_) i hi
  · have hh_le : h (x (Fin.last m)) - ε₀ ≤ 0 := by linarith [hh_small (x (Fin.last m)) hlast]
    have h1 : (∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) *
        (h (x (Fin.last m)) - ε₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hprod_nn hh_le
    have h2 : 0 ≤ (∑ l : Fin m, w l *
        (Real.cos (Real.pi * x (Fin.castSucc l)) ^ 2 *
          ∏ j ∈ Finset.univ.erase l, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2)) *
        h (x (Fin.last m)) :=
      mul_nonneg hsum_nn (hh_nn _)
    linarith
  · have hsin_le :
        Real.sin (Real.pi * x (Fin.castSucc i₀)) ^ 2 ≤
          w i₀ * Real.cos (Real.pi * x (Fin.castSucc i₀)) ^ 2 :=
      sin_sq_le_tan_sq_mul_cos_sq_of_distInt_le (hδ_lt i₀) hi₀
    have hprod_le_term :
        (∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) ≤
          w i₀ * (Real.cos (Real.pi * x (Fin.castSucc i₀)) ^ 2 *
            ∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) (Finset.mem_univ i₀), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsin_le (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)
    have hterm_le_sum :
        w i₀ * (Real.cos (Real.pi * x (Fin.castSucc i₀)) ^ 2 *
          ∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) ≤
        ∑ l : Fin m, w l * (Real.cos (Real.pi * x (Fin.castSucc l)) ^ 2 *
          ∏ j ∈ Finset.univ.erase l, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) :=
      Finset.single_le_sum
        (f := fun l ↦ w l * (Real.cos (Real.pi * x (Fin.castSucc l)) ^ 2 *
          ∏ j ∈ Finset.univ.erase l, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2))
        (fun l _ ↦ mul_nonneg (hw_nn l)
          (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)))
        (Finset.mem_univ i₀)
    have hprod_le_sum := le_trans hprod_le_term hterm_le_sum
    have hmul :
        (∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) * h (x (Fin.last m)) ≤
          (∑ l : Fin m, w l * (Real.cos (Real.pi * x (Fin.castSucc l)) ^ 2 *
            ∏ j ∈ Finset.univ.erase l, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2)) *
            h (x (Fin.last m)) :=
      mul_le_mul_of_nonneg_right hprod_le_sum (hh_nn _)
    have hε_prod : 0 ≤ (∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2) * ε₀ :=
      mul_nonneg hprod_nn hε₀
    linarith

lemma sum_fin_three_snoc {m : ℕ} (g : (Fin (m + 1) → Fin 3) → ℝ) :
    (∑ ε : Fin (m + 1) → Fin 3, g ε) =
      ∑ ε' : Fin m → Fin 3, (g (Fin.snoc ε' 0) + g (Fin.snoc ε' 1) + g (Fin.snoc ε' 2)) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin 3)).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rfl

/-- Low-frequency Fourier-cosine coefficient of `asymmetricMinorant w (1 + h₁ cos(2π ·)) ε₀` at
mode `ε : Fin (m + 1) → Fin 3`. -/
noncomputable def asymmetricLowCoeff {m : ℕ} (w : Fin m → ℝ) (ε₀ h₁ : ℝ)
    (ε : Fin (m + 1) → Fin 3) : ℝ :=
  let ε' : Fin m → Fin 3 := fun j ↦ ε (Fin.castSucc j)
  let S' := signedSupport (signVec ε')
  let W_S' := ∑ i : Fin m, if i ∈ S' then -(w i) else w i
  if ε (Fin.last m) = 0 then
    (2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ S'.card * (1 - ε₀ - W_S')
  else
    (-h₁) * (2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ (S'.card + 1) * (1 - W_S')

/-- **Master `[0, 1]` Orbit Mean Lower Bound for Asymmetric Spectral-Gap Minorants**:
if `h(y) = 1 + h₁ cos(2π y) + ∑_{r ∈ R} c_r cos(2π r y)` has all high harmonics in the fastest-runner
spectral gap `|r| ≥ m` (`1 ≤ m`), `h₁ ≤ 0`, `w_i ≥ 0`, `0 ≤ ε₀`, `∑ w_i ≤ 1 - ε₀`, and
`v : Fin (m + 1) → ℤ` satisfies `IsPositiveStrictMono v` and `NoOddSignedRelation v`, then
`∫ t in 0..1, asymmetricMinorant w h ε₀ (t v) ≥ 2^{-m} (1 - ε₀ - ∑_{i < m} w_i)`. -/
theorem integral_asymmetricMinorant_ge {m : ℕ} (hm : 1 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {ε₀ h₁ : ℝ} (hε₀ : 0 ≤ ε₀) (hW : (∑ i : Fin m, w i) ≤ 1 - ε₀) (hh₁ : h₁ ≤ 0)
    {R : Finset ℤ} (hR : ∀ r ∈ R, (m : ℤ) ≤ |r|) (c : ℤ → ℝ)
    {h : ℝ → ℝ}
    (hh_eq : ∀ y : ℝ, h y = 1 + h₁ * Real.cos (2 * Real.pi * y) +
      ∑ r ∈ R, c r * Real.cos (2 * Real.pi * (r : ℝ) * y)) :
    (2 : ℝ)⁻¹ ^ m * (1 - ε₀ - ∑ i : Fin m, w i) ≤
      ∫ t in (0 : ℝ)..1, asymmetricMinorant w h ε₀ (fun i ↦ t * (v i : ℝ)) := by
  let h_low : ℝ → ℝ := fun y ↦ 1 + h₁ * Real.cos (2 * Real.pi * y)
  let P_riez : ℝ → ℝ := fun t ↦
    rieszPoly w (fun j ↦ t * (v (Fin.castSucc j) : ℝ))
  have hdecomp :
      (fun t : ℝ ↦ asymmetricMinorant w h ε₀ (fun i ↦ t * (v i : ℝ))) =
      fun t : ℝ ↦
        asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ)) +
          ∑ r ∈ R, c r * (P_riez t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) := by
    ext t
    unfold asymmetricMinorant P_riez rieszPoly
    rw [hh_eq (t * (v (Fin.last m) : ℝ))]
    dsimp [h_low]
    have hdist :
        ((∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) -
          ∑ i : Fin m, w i *
            (Real.cos (Real.pi * (t * (v (Fin.castSucc i) : ℝ))) ^ 2 *
              ∏ j ∈ Finset.univ.erase i,
                Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2)) *
          (∑ r ∈ R, c r * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) =
        ∑ r ∈ R, c r *
          (((∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) -
            ∑ i : Fin m, w i *
              (Real.cos (Real.pi * (t * (v (Fin.castSucc i) : ℝ))) ^ 2 *
                ∏ j ∈ Finset.univ.erase i,
                  Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2)) *
            Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  have hcont_low : Continuous (fun t : ℝ ↦ asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ))) :=
    continuous_asymmetricMinorant w
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      ε₀ v
  have hcont_Priez : Continuous P_riez := by
    have heq : P_riez = fun t ↦ asymmetricMinorant w (fun _ ↦ 1) 0 (fun i ↦ t * (v i : ℝ)) := by
      ext t; unfold P_riez rieszPoly asymmetricMinorant; ring
    rw [heq]
    exact continuous_asymmetricMinorant w continuous_const 0 v
  have hhigh_zero :
      (∫ t in (0 : ℝ)..1,
        ∑ r ∈ R, c r * (P_riez t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ))))) = 0 := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro r hr_mem
      rw [intervalIntegral.integral_const_mul]
      have hr_int :
          (∫ t in (0 : ℝ)..1,
            P_riez t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) = 0 := by
        have hP_exp :
            (fun t : ℝ ↦ P_riez t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) =
            fun t : ℝ ↦
              (∑ ε : Fin m → Fin 3,
                ((2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card *
                  (1 - ∑ i : Fin m,
                    if i ∈ signedSupport (signVec ε) then -(w i) else w i)) *
                  Real.cos (2 * Real.pi *
                    ∑ j : Fin m, (signVec ε j : ℝ) * (t * (v (Fin.castSucc j) : ℝ)))) *
                Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ))) := by
          ext t
          dsimp [P_riez]
          rw [rieszPoly_eq_sum_cos, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun ε _ ↦ by ring
        rw [hP_exp]
        exact integral_signedCosSum_mul_high_mode_eq_zero hm hv _ (hR r hr_mem)
      rw [hr_int, mul_zero]
    · intro r _
      exact (continuous_const.mul (hcont_Priez.mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
  rw [hdecomp, intervalIntegral.integral_add (hcont_low.intervalIntegrable 0 1)]
  · rw [hhigh_zero, add_zero]
    have hlow_exp :
        (fun t : ℝ ↦ asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ))) =
        fun t : ℝ ↦ ∑ ε : Fin (m + 1) → Fin 3,
          asymmetricLowCoeff w ε₀ h₁ ε * Real.cos (2 * Real.pi *
            (((∑ i : Fin (m + 1), signVec ε i * v i : ℤ) : ℝ) * t)) := by
      ext t
      have hlhs :
          asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ)) =
            ∑ ε' : Fin m → Fin 3,
              ((2 : ℝ)⁻¹ ^ m * ((-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card *
                (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) *
                Real.cos (2 * Real.pi *
                  ∑ j : Fin m, (signVec ε' j : ℝ) * (t * (v (Fin.castSucc j) : ℝ)))) *
                (1 + h₁ * Real.cos (2 * Real.pi * (t * (v (Fin.last m) : ℝ)))) -
              ε₀ * ((2 : ℝ)⁻¹ ^ m * ((-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card *
                Real.cos (2 * Real.pi *
                  ∑ j : Fin m, (signVec ε' j : ℝ) * (t * (v (Fin.castSucc j) : ℝ)))))) := by
        have h1 :
            asymmetricMinorant w h_low ε₀ (fun i ↦ t * (v i : ℝ)) =
              rieszPoly w (fun j ↦ t * (v (Fin.castSucc j) : ℝ)) *
                (1 + h₁ * Real.cos (2 * Real.pi * (t * (v (Fin.last m) : ℝ)))) -
              ε₀ * (∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) := by
          unfold asymmetricMinorant rieszPoly h_low
          ring
        rw [h1, rieszPoly_eq_sum_cos, prod_sin_sq_pi, Finset.mul_sum, Finset.sum_mul,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hrhs :
          (∑ ε : Fin (m + 1) → Fin 3,
            asymmetricLowCoeff w ε₀ h₁ ε * Real.cos (2 * Real.pi *
              (((∑ i : Fin (m + 1), signVec ε i * v i : ℤ) : ℝ) * t))) =
          ∑ ε' : Fin m → Fin 3,
            (asymmetricLowCoeff w ε₀ h₁ (Fin.snoc ε' 0) *
              Real.cos (2 * Real.pi *
                (((∑ i : Fin (m + 1), signVec (Fin.snoc ε' 0) i * v i : ℤ) : ℝ) * t)) +
             asymmetricLowCoeff w ε₀ h₁ (Fin.snoc ε' 1) *
              Real.cos (2 * Real.pi *
                (((∑ i : Fin (m + 1), signVec (Fin.snoc ε' 1) i * v i : ℤ) : ℝ) * t)) +
             asymmetricLowCoeff w ε₀ h₁ (Fin.snoc ε' 2) *
              Real.cos (2 * Real.pi *
                (((∑ i : Fin (m + 1), signVec (Fin.snoc ε' 2) i * v i : ℤ) : ℝ) * t))) := by
        exact sum_fin_three_snoc _
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl fun ε' _ ↦ ?_
      let A : ℝ := 2 * Real.pi * ∑ j : Fin m, (signVec ε' j : ℝ) * (t * (v (Fin.castSucc j) : ℝ))
      let B : ℝ := 2 * Real.pi * (t * (v (Fin.last m) : ℝ))
      have harg0 :
          2 * Real.pi * (((∑ i : Fin (m + 1), signVec (Fin.snoc ε' 0) i * v i : ℤ) : ℝ) * t) = A := by
        rw [Fin.sum_univ_castSucc]
        simp only [signVec, Fin.snoc_castSucc, Fin.snoc_last, signVal_zero, zero_mul, add_zero]
        dsimp [A, signVec]
        push_cast
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have harg1 :
          2 * Real.pi * (((∑ i : Fin (m + 1), signVec (Fin.snoc ε' 1) i * v i : ℤ) : ℝ) * t) = A + B := by
        rw [Fin.sum_univ_castSucc]
        simp only [signVec, Fin.snoc_castSucc, Fin.snoc_last, signVal_one, one_mul]
        dsimp [A, B, signVec]
        push_cast
        rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
        · ring
      have harg2 :
          2 * Real.pi * (((∑ i : Fin (m + 1), signVec (Fin.snoc ε' 2) i * v i : ℤ) : ℝ) * t) = A - B := by
        rw [Fin.sum_univ_castSucc]
        simp only [signVec, Fin.snoc_castSucc, Fin.snoc_last, signVal_two]
        dsimp [A, B, signVec]
        push_cast
        have hsum_eq :
            2 * Real.pi * ((∑ x : Fin m, (signVal (ε' x) : ℝ) * (v (Fin.castSucc x) : ℝ) +
              (-1 : ℝ) * (v (Fin.last m) : ℝ)) * t) =
            2 * Real.pi * ((∑ x : Fin m, (signVal (ε' x) : ℝ) * (v (Fin.castSucc x) : ℝ)) * t) -
              2 * Real.pi * (t * (v (Fin.last m) : ℝ)) := by
          ring
        rw [hsum_eq]
        congr 1
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hc0 : asymmetricLowCoeff w ε₀ h₁ (Fin.snoc ε' 0) =
          (2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card *
            (1 - ε₀ - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) := by
        unfold asymmetricLowCoeff
        simp
      have hc1 : asymmetricLowCoeff w ε₀ h₁ (Fin.snoc ε' 1) =
          (-h₁) * (2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ ((signedSupport (signVec ε')).card + 1) *
            (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) := by
        unfold asymmetricLowCoeff
        have h1ne : (1 : Fin 3) ≠ 0 := by decide
        simp [h1ne]
      have hc2 : asymmetricLowCoeff w ε₀ h₁ (Fin.snoc ε' 2) =
          (-h₁) * (2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ ((signedSupport (signVec ε')).card + 1) *
            (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) := by
        unfold asymmetricLowCoeff
        have h2ne : (2 : Fin 3) ≠ 0 := by decide
        simp [h2ne]
      rw [harg0, harg1, harg2, hc0, hc1, hc2]
      change (2 : ℝ)⁻¹ ^ m * ((-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card *
          (1 - ∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) * Real.cos A) *
          (1 + h₁ * Real.cos B) -
        ε₀ * ((2 : ℝ)⁻¹ ^ m * ((-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card * Real.cos A)) = _
      rw [pow_succ, Real.cos_add, Real.cos_sub]
      ring
    rw [hlow_exp, intervalIntegral.integral_finsetSum]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1) → Fin 3))]
      have hzero_term :
          (∫ t in (0 : ℝ)..1,
            asymmetricLowCoeff w ε₀ h₁ 0 * Real.cos (2 * Real.pi *
              (((∑ i : Fin (m + 1), signVec (0 : Fin (m + 1) → Fin 3) i * v i : ℤ) : ℝ) * t))) =
          (2 : ℝ)⁻¹ ^ m * (1 - ε₀ - ∑ i : Fin m, w i) := by
        simp only [signVec_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Int.cast_zero,
          mul_zero, Real.cos_zero, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          one_mul]
        unfold asymmetricLowCoeff
        have hempty : signedSupport (signVec (fun _ : Fin m ↦ (0 : Fin 3))) = ∅ :=
          signedSupport_signVec_zero m
        simp [hempty]
      rw [hzero_term]
      have hrest_nn :
          0 ≤ ∑ ε ∈ Finset.univ.erase (0 : Fin (m + 1) → Fin 3),
            ∫ t in (0 : ℝ)..1,
              asymmetricLowCoeff w ε₀ h₁ ε * Real.cos (2 * Real.pi *
                (((∑ i : Fin (m + 1), signVec ε i * v i : ℤ) : ℝ) * t)) := by
        apply Finset.sum_nonneg
        intro ε hε_mem
        have hε_ne : ε ≠ 0 := (Finset.mem_erase.mp hε_mem).1
        rw [intervalIntegral.integral_const_mul]
        have hmul_assoc :
            (fun t : ℝ ↦ Real.cos (2 * Real.pi *
              (((∑ i : Fin (m + 1), signVec ε i * v i : ℤ) : ℝ) * t))) =
            fun t : ℝ ↦ Real.cos (2 * Real.pi *
              ((∑ i : Fin (m + 1), signVec ε i * v i : ℤ) : ℝ) * t) := by
          ext t; congr 1; ring
        rw [hmul_assoc, integral_cos_two_pi_int_mul]
        by_cases hsum0 : (∑ i : Fin (m + 1), signVec ε i * v i) = 0
        · simp only [hsum0, ↓reduceIte, mul_one]
          have hrel : IsSignedRelation v (signVec ε) :=
            ⟨isSignedVec_signVec ε, (signVec_ne_zero_iff ε).mpr hε_ne, hsum0⟩
          have heven : Even (signedSupport (signVec ε)).card :=
            (signed_relation_even_card_ge_four hv hno hrel).1
          unfold asymmetricLowCoeff
          let ε' : Fin m → Fin 3 := fun j ↦ ε (Fin.castSucc j)
          have hW_le :
              (∑ i : Fin m, if i ∈ signedSupport (signVec ε') then -(w i) else w i) ≤
                ∑ i : Fin m, w i := by
            rw [sum_signed_weights_eq]
            have hsub_nn : 0 ≤ ∑ i ∈ signedSupport (signVec ε'), w i :=
              Finset.sum_nonneg fun i _ ↦ hw i
            linarith
          have hsnoc : ε = Fin.snoc ε' (ε (Fin.last m)) := by
            ext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp
            · simp [ε']
          by_cases hlast0 : ε (Fin.last m) = 0
          · simp only [hlast0, ↓reduceIte]
            have hcard_eq :
                (signedSupport (signVec ε')).card = (signedSupport (signVec ε)).card := by
              conv_rhs => rw [hsnoc, hlast0, signedSupport_snoc_zero, Finset.card_map]
            have hpow_pos : 0 ≤ (-1 / 2 : ℝ) ^ (signedSupport (signVec ε')).card := by
              rw [hcard_eq]
              exact Even.pow_nonneg heven _
            exact mul_nonneg (mul_nonneg (by positivity) hpow_pos) (by linarith)
          · simp only [hlast0, ↓reduceIte]
            have hcard_eq :
                (signedSupport (signVec ε')).card + 1 = (signedSupport (signVec ε)).card := by
              conv_rhs =>
                rw [hsnoc, signedSupport_snoc_ne_zero ε' hlast0,
                  Finset.card_insert_of_notMem (last_notMem_map_castSucc _), Finset.card_map]
            have hpow_pos : 0 ≤ (-1 / 2 : ℝ) ^ ((signedSupport (signVec ε')).card + 1) := by
              rw [hcard_eq]
              exact Even.pow_nonneg heven _
            exact mul_nonneg
              (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hpow_pos) (by linarith)
        · simp [hsum0]
      linarith
    · intro ε _
      exact (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul
          (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  · exact (continuous_finsetSum R fun r _ ↦ continuous_const.mul (hcont_Priez.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.mul continuous_const))))).intervalIntegrable 0 1

end TruthMines.LonelyRunnerSpectralGap
