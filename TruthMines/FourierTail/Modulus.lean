module

public import TruthMines.FourierTail.Classification

/-!
# Sharp general-cost optimal transport modulus under frequency-dependent Fourier bounds

Determines the sharp worst-case optimal transport cost
`sup_{μ, ν ∈ 𝒫(B₁)} inf_{γ ∈ Π(μ, ν)} ∫ Φ(dist x y) dγ`
for arbitrary monotone transport costs `Φ : ℝ → ℝ` with `Φ 0 = 0` (requiring neither subadditivity
as in Borda 2021 nor positive Lebesgue density lower bounds `μ ≥ c Vol` as in Borda–Cuenin 2025)
and general frequency-dependent radial Fourier discrepancy budgets `M : Budget a b` (generalizing
the `d = 1`, `W₁`, linear-weight modulus of Slipantschuk–Herwig–Junge–Koltai 2026 and the linear
IPM spectral-profile moduli of Pegoraro 2026 to nonlinear optimal transport in every dimension).
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset SlicingSharpness CriticalFourierDisk

variable {a b : ℝ} {d : ℕ}

/-- Standard dyadic distance grid `t_i = 2^(-i)` on `(0, 1]`. -/
def dyadic (i : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ i

@[simp] lemma dyadic_zero : dyadic 0 = 1 := by simp [dyadic]

lemma dyadic_pos (i : ℕ) : 0 < dyadic i := by
  unfold dyadic
  positivity

lemma dyadic_succ (i : ℕ) : dyadic (i + 1) = (2 : ℝ)⁻¹ * dyadic i := by
  unfold dyadic
  ring

lemma two_mul_dyadic_succ (i : ℕ) : 2 * dyadic (i + 1) = dyadic i := by
  rw [dyadic_succ]
  ring

lemma dyadic_le_one (i : ℕ) : dyadic i ≤ 1 :=
  pow_le_one₀ (by positivity) (by norm_num)

lemma dyadic_anti : Antitone dyadic :=
  fun _ _ hij => pow_le_pow_of_le_one (by positivity) (by norm_num) hij

lemma dyadic_sub_mul {i j : ℕ} (hij : i ≤ j) :
    dyadic (j - i) * dyadic i = dyadic j := by
  unfold dyadic
  rw [← pow_add, Nat.sub_add_cancel hij]

lemma grid_dyadic : Grid dyadic :=
  ⟨dyadic_pos, by simp [dyadic], fun i => (two_mul_dyadic_succ i).le⟩

lemma weight_dyadic_lower (M : Budget a b) (d : ℕ) {i j : ℕ} (hij : i ≤ j) :
    M.weight d (dyadic j) ≤ (dyadic (j - i)) ^ (a + loss d) * M.weight d (dyadic i) := by
  have hle : dyadic j ≤ dyadic i := dyadic_anti hij
  have hw := M.weight_lower d (dyadic_pos j) hle
  have hpos : 0 < dyadic i ^ (a + loss d) := Real.rpow_pos_of_pos (dyadic_pos i) _
  apply le_of_mul_le_mul_right _ hpos
  refine hw.trans_eq ?_
  rw [← dyadic_sub_mul hij, Real.mul_rpow (dyadic_pos _).le (dyadic_pos _).le]
  ring

lemma weight_dyadic_upper (M : Budget a b) (d : ℕ) {i j : ℕ} (hij : i ≤ j) :
    M.weight d (dyadic i) ≤ ((2 : ℝ) ^ (j - i)) ^ (b + loss d) * M.weight d (dyadic j) := by
  have hle : dyadic j ≤ dyadic i := dyadic_anti hij
  have hw := M.weight_upper d (dyadic_pos j) hle
  have hpos : 0 < dyadic j ^ (b + loss d) := Real.rpow_pos_of_pos (dyadic_pos j) _
  apply le_of_mul_le_mul_right _ hpos
  refine hw.trans_eq ?_
  have hmul : dyadic i = (2 : ℝ) ^ (j - i) * dyadic j := by
    rw [← dyadic_sub_mul hij, ← mul_assoc]
    unfold dyadic
    have hcancel : (2 : ℝ) ^ (j - i) * (2 : ℝ)⁻¹ ^ (j - i) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hcancel, one_mul]
  rw [hmul]
  rw [Real.mul_rpow (by positivity) (dyadic_pos _).le]
  ring

lemma weight_dyadic_geometric (M : Budget a b) (d : ℕ) (hp : 1 < a + loss d)
    {i j : ℕ} (hij : i ≤ j) :
    M.weight d (dyadic j) ≤ dyadic (j - i) * M.weight d (dyadic i) := by
  refine (weight_dyadic_lower M d hij).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_le_one (dyadic_pos _).le (dyadic_le_one _) hp.le)
    (M.weight_pos d (dyadic_pos i)).le

lemma sum_four_inv_pow_le (N : ℕ) : ∑ k ∈ range N, ((4 : ℝ)⁻¹) ^ k ≤ 4 / 3 := by
  have h_eq : ∀ m : ℕ, ∑ k ∈ range m, ((4 : ℝ)⁻¹) ^ k + (4 / 3) * ((4 : ℝ)⁻¹) ^ m = 4 / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linear_combination ih
  have hpos : 0 ≤ (4 / 3) * ((4 : ℝ)⁻¹) ^ N := by positivity
  linarith [h_eq N]

lemma sum_weight_dyadic_sq_le (M : Budget a b) (d : ℕ) (hp : 1 < a + loss d)
    (i N : ℕ) :
    ∑ j ∈ Finset.Icc i N, (M.weight d (dyadic j)) ^ 2 ≤ (4 / 3) * (M.weight d (dyadic i)) ^ 2 := by
  by_cases hiN : i ≤ N
  · have hterm : ∀ j ∈ Finset.Icc i N,
        (M.weight d (dyadic j)) ^ 2 ≤ ((4 : ℝ)⁻¹) ^ (j - i) * (M.weight d (dyadic i)) ^ 2 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hw := weight_dyadic_geometric M d hp hj.1
      have hsq : (M.weight d (dyadic j)) ^ 2 ≤ (dyadic (j - i) * M.weight d (dyadic i)) ^ 2 :=
        pow_le_pow_left₀ (M.weight_pos d (dyadic_pos j)).le hw 2
      refine hsq.trans_eq ?_
      unfold dyadic
      rw [mul_pow, ← pow_mul, mul_comm (j - i) 2, pow_mul]
      norm_num
    refine (sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hbij : ∑ j ∈ Finset.Icc i N, ((4 : ℝ)⁻¹) ^ (j - i) =
        ∑ k ∈ range (N - i + 1), ((4 : ℝ)⁻¹) ^ k := by
      refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_range] at hk; refine ⟨i + k, ?_, by omega⟩
        rw [Finset.mem_Icc]; omega
      · intros; rfl
    rw [hbij]
    exact sum_four_inv_pow_le _
  · rw [Finset.Icc_eq_empty hiN, Finset.sum_empty]
    positivity

lemma exists_weight_dyadic_le_one (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) :
    ∃ i : ℕ, M.weight d (dyadic i) ≤ 1 := by
  have hexp : 0 < a + loss d := add_pos ha (loss_pos d)
  have hr_lt : ((2 : ℝ)⁻¹) ^ (a + loss d) < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) hexp
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (M.weight_pos d (dyadic_pos 0))) hr_lt
  refine ⟨i, ?_⟩
  have hw := weight_dyadic_lower M d (Nat.zero_le i)
  rw [Nat.sub_zero] at hw
  have hpow : (dyadic i) ^ (a + loss d) = (((2 : ℝ)⁻¹) ^ (a + loss d)) ^ i := by
    unfold dyadic
    rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) i, ← Real.rpow_mul (by positivity),
      mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [hpow] at hw
  refine hw.trans ?_
  have hmul := mul_lt_mul_of_pos_right hi (M.weight_pos d (dyadic_pos 0))
  rw [inv_mul_cancel₀ (M.weight_pos d (dyadic_pos 0)).ne'] at hmul
  exact hmul.le

/-- First dyadic scale index `k` at which `M.weight d (2^(-k)) ≤ 1`. -/
def criticalIndex (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) : ℕ :=
  Nat.find (exists_weight_dyadic_le_one M d ha)

lemma weight_criticalIndex_le_one (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) :
    M.weight d (dyadic (criticalIndex M d ha)) ≤ 1 :=
  Nat.find_spec (exists_weight_dyadic_le_one M d ha)

lemma one_lt_weight_of_lt_criticalIndex {M : Budget a b} {d : ℕ} [NeZero d] {ha : 0 < a}
    {i : ℕ} (hi : i < criticalIndex M d ha) :
    1 < M.weight d (dyadic i) :=
  not_le.mp (Nat.find_min (exists_weight_dyadic_le_one M d ha) hi)

/-- Explicit closed-form variational modulus for general-cost optimal transport `∫ Φ(dist x y) dγ`
on the unit ball under frequency-dependent Fourier budget `M`. -/
def costModulus (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a)
    (s : ℝ) (Φ : ℝ → ℝ) : ℝ :=
  let k := criticalIndex M d ha
  Φ (2 * s * dyadic k) +
    √(∑ i ∈ range k, ((Φ (2 * s * dyadic i) - Φ (s * dyadic i)) / M.weight d (dyadic i)) ^ 2)

lemma costModulus_nonneg (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a)
    {s : ℝ} (hs : 0 ≤ s) {Φ : ℝ → ℝ} (hΦ : Monotone Φ) (hΦ0 : Φ 0 = 0) :
    0 ≤ costModulus M d ha s Φ := by
  unfold costModulus
  have h1 : 0 ≤ Φ (2 * s * dyadic (criticalIndex M d ha)) := by
    rw [← hΦ0]
    exact hΦ (mul_nonneg (mul_nonneg (by norm_num) hs) (dyadic_pos _).le)
  exact add_nonneg h1 (Real.sqrt_nonneg _)

/-! ### Integrability on the unit ball and finite dyadic telescoping -/

lemma ae_dist_le_two {μ ν : Measure (Space d)} {η : Measure (Space d × Space d)}
    (hμ : Inside μ 1) (hν : Inside ν 1) (hl : η.fst = μ) (hr : η.snd = ν) :
    ∀ᵐ z ∂η, dist z.1 z.2 ≤ 2 := by
  have hμ' : ∀ᵐ x ∂Measure.map Prod.fst η, ‖x‖ ≤ 1 := by
    change ∀ᵐ x ∂η.fst, ‖x‖ ≤ 1
    rw [hl]
    exact hμ
  have hν' : ∀ᵐ x ∂Measure.map Prod.snd η, ‖x‖ ≤ 1 := by
    change ∀ᵐ x ∂η.snd, ‖x‖ ≤ 1
    rw [hr]
    exact hν
  have h1 : ∀ᵐ z ∂η, ‖z.1‖ ≤ 1 := ae_of_ae_map measurable_fst.aemeasurable hμ'
  have h2 : ∀ᵐ z ∂η, ‖z.2‖ ≤ 1 := ae_of_ae_map measurable_snd.aemeasurable hν'
  filter_upwards [h1, h2] with z hz1 hz2
  calc
    dist z.1 z.2 = ‖z.1 - z.2‖ := dist_eq_norm _ _
    _ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add hz1 hz2
    _ = 2 := by norm_num

lemma integrable_cost_of_inside {μ ν : Measure (Space d)} {η : Measure (Space d × Space d)}
    [IsProbabilityMeasure η] (hμ : Inside μ 1) (hν : Inside ν 1)
    (hl : η.fst = μ) (hr : η.snd = ν) {Φ : ℝ → ℝ} (hΦ : Monotone Φ) (hΦ0 : Φ 0 = 0) :
    Integrable (fun z => Φ (dist z.1 z.2)) η := by
  have hmeas : AEStronglyMeasurable (fun z : Space d × Space d => Φ (dist z.1 z.2)) η :=
    (hΦ.measurable.comp continuous_dist.measurable).aestronglyMeasurable
  refine Integrable.of_bound hmeas (Φ 2) ?_
  filter_upwards [ae_dist_le_two hμ hν hl hr] with z hz
  have hnn : 0 ≤ Φ (dist z.1 z.2) := by
    rw [← hΦ0]
    exact hΦ dist_nonneg
  rw [Real.norm_of_nonneg hnn]
  exact hΦ hz

lemma integral_indicator_dist {η : Measure (Space d × Space d)} [IsProbabilityMeasure η]
    (c r : ℝ) :
    (∫ z, ({w : Space d × Space d | r ≤ dist w.1 w.2}.indicator (fun _ => c) z) ∂η) =
      c * distTail η r := by
  have hm : MeasurableSet {w : Space d × Space d | r ≤ dist w.1 w.2} :=
    measurableSet_le measurable_const continuous_dist.measurable
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm, distTail]

lemma integrable_indicator_dist {η : Measure (Space d × Space d)} [IsProbabilityMeasure η]
    (c r : ℝ) :
    Integrable ({w : Space d × Space d | r ≤ dist w.1 w.2}.indicator (fun _ => c)) η :=
  (integrable_const c).indicator (measurableSet_le measurable_const continuous_dist.measurable)

lemma monotone_telescope_upper {Φ : ℝ → ℝ} (hΦ : Monotone Φ) {s : ℝ} (hs : 0 ≤ s)
    {z : Space d × Space d} (hz : dist z.1 z.2 ≤ 2 * s) (k : ℕ) :
    Φ (dist z.1 z.2) ≤ Φ (2 * s * dyadic k) +
      ∑ i ∈ range k,
        ({w : Space d × Space d | s * dyadic i ≤ dist w.1 w.2}.indicator
          (fun _ => Φ (2 * s * dyadic i) - Φ (s * dyadic i)) z) := by
  induction k with
  | zero =>
    simp only [dyadic_zero, mul_one, range_zero, sum_empty, add_zero]
    exact hΦ hz
  | succ k ih =>
    rw [sum_range_succ]
    have hstep : 2 * s * dyadic (k + 1) = s * dyadic k := by
      rw [dyadic_succ]
      ring
    by_cases hzk : s * dyadic k ≤ dist z.1 z.2
    · have hind :
          ({w : Space d × Space d | s * dyadic k ≤ dist w.1 w.2}.indicator
            (fun _ => Φ (2 * s * dyadic k) - Φ (s * dyadic k)) z) =
          Φ (2 * s * dyadic k) - Φ (s * dyadic k) := by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hzk, ↓reduceIte]
      rw [hind, hstep]
      linarith [ih]
    · have hzk_lt : dist z.1 z.2 < s * dyadic k := lt_of_not_ge hzk
      have hterm_nn : ∀ i ∈ range (k + 1),
          0 ≤ ({w : Space d × Space d | s * dyadic i ≤ dist w.1 w.2}.indicator
            (fun _ => Φ (2 * s * dyadic i) - Φ (s * dyadic i)) z) := by
        intro i _
        refine Set.indicator_nonneg (fun _ _ => sub_nonneg.mpr (hΦ ?_)) z
        have hd : 0 ≤ s * dyadic i := mul_nonneg hs (dyadic_pos i).le
        linarith
      have hsum_nn : 0 ≤ ∑ i ∈ range k,
          ({w : Space d × Space d | s * dyadic i ≤ dist w.1 w.2}.indicator
            (fun _ => Φ (2 * s * dyadic i) - Φ (s * dyadic i)) z) +
          ({w : Space d × Space d | s * dyadic k ≤ dist w.1 w.2}.indicator
            (fun _ => Φ (2 * s * dyadic k) - Φ (s * dyadic k)) z) := by
        rw [← sum_range_succ]
        exact sum_nonneg hterm_nn
      have hle : Φ (dist z.1 z.2) ≤ Φ (2 * s * dyadic (k + 1)) := by
        rw [hstep]
        exact hΦ hzk_lt.le
      linarith

lemma monotone_telescope_lower {Φ : ℝ → ℝ} (hΦ : Monotone Φ) (hΦ0 : Φ 0 = 0)
    {s : ℝ} (hs : 0 ≤ s) (z : Space d × Space d) (k : ℕ) :
    ({w : Space d × Space d | 2 * s * dyadic k ≤ dist w.1 w.2}.indicator
        (fun _ => Φ (2 * s * dyadic k)) z) +
      ∑ i ∈ range k,
        ({w : Space d × Space d | 2 * s * dyadic i ≤ dist w.1 w.2}.indicator
          (fun _ => Φ (2 * s * dyadic i) - Φ (s * dyadic i)) z) ≤
      Φ (dist z.1 z.2) := by
  induction k with
  | zero =>
    simp only [dyadic_zero, mul_one, range_zero, sum_empty, add_zero]
    by_cases hz : 2 * s ≤ dist z.1 z.2
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hz, ↓reduceIte]
      exact hΦ hz
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hz, ↓reduceIte]
      rw [← hΦ0]
      exact hΦ dist_nonneg
  | succ k ih =>
    rw [sum_range_succ]
    have hstep : 2 * s * dyadic (k + 1) = s * dyadic k := by
      rw [dyadic_succ]
      ring
    by_cases hzk : 2 * s * dyadic k ≤ dist z.1 z.2
    · have hzk1 : 2 * s * dyadic (k + 1) ≤ dist z.1 z.2 := by
        have hle : dyadic (k + 1) ≤ dyadic k := dyadic_anti (Nat.le_succ k)
        exact (mul_le_mul_of_nonneg_left hle (by linarith)).trans hzk
      have hi_k1 : ({w : Space d × Space d | 2 * s * dyadic (k + 1) ≤ dist w.1 w.2}.indicator
          (fun _ => Φ (2 * s * dyadic (k + 1))) z) = Φ (2 * s * dyadic (k + 1)) := by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hzk1, ↓reduceIte]
      have hi_diff : ({w : Space d × Space d | 2 * s * dyadic k ≤ dist w.1 w.2}.indicator
          (fun _ => Φ (2 * s * dyadic k) - Φ (s * dyadic k)) z) =
          Φ (2 * s * dyadic k) - Φ (s * dyadic k) := by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hzk, ↓reduceIte]
      have hi1 : ({w : Space d × Space d | 2 * s * dyadic k ≤ dist w.1 w.2}.indicator
          (fun _ => Φ (2 * s * dyadic k)) z) = Φ (2 * s * dyadic k) := by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hzk, ↓reduceIte]
      rw [hi_k1, hi_diff, hstep]
      linarith [ih, hi1]
    · have hzero : ∀ i ∈ range (k + 1),
          ({w : Space d × Space d | 2 * s * dyadic i ≤ dist w.1 w.2}.indicator
            (fun _ => Φ (2 * s * dyadic i) - Φ (s * dyadic i)) z) = 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hnot : ¬ (2 * s * dyadic i ≤ dist z.1 z.2) := by
          intro hzi
          apply hzk
          have hle : dyadic k ≤ dyadic i := dyadic_anti (Nat.lt_succ_iff.mp hi)
          exact (mul_le_mul_of_nonneg_left hle (by linarith)).trans hzi
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hnot, ↓reduceIte]
      rw [← sum_range_succ, Finset.sum_eq_zero hzero, add_zero]
      by_cases hzk1 : 2 * s * dyadic (k + 1) ≤ dist z.1 z.2
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hzk1, ↓reduceIte]
        exact hΦ hzk1
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hzk1, ↓reduceIte]
        rw [← hΦ0]
        exact hΦ dist_nonneg

/-! ### Running-maximum admissibility and the universal general-cost modulus theorem -/

lemma range_succ_nonempty (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩

lemma runningMax_admissible (M : Budget a b) (d : ℕ) (hp : 1 < a + loss d)
    {h : ℕ → ℝ} (h_nn : ∀ i, 0 ≤ h i) (h_unit : ∀ i, h i ≤ 1)
    (h_sq : ∀ N, ∑ i ∈ range (N + 1), (M.weight d (dyadic i) * h i) ^ 2 ≤ 3 / 4) :
    let g := fun j : ℕ => (range (j + 1)).sup' (range_succ_nonempty j) h
    Admissible M d dyadic g ∧ ∀ i, h i ≤ g i := by
  intro g
  have hg_ge : ∀ i, h i ≤ g i := fun i =>
    Finset.le_sup' h (Finset.mem_range.mpr (Nat.lt_succ_self i))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hg_ge⟩
  · intro j
    exact (h_nn j).trans (hg_ge j)
  · intro i j hij
    exact Finset.sup'_mono h (Finset.range_mono (Nat.add_le_add_right hij 1)) (range_succ_nonempty i)
  · intro j
    exact Finset.sup'_le (range_succ_nonempty j) h (fun i _ => h_unit i)
  · intro N
    have hgj_sq : ∀ j, (g j) ^ 2 ≤ ∑ i ∈ range (j + 1), (h i) ^ 2 := by
      intro j
      obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' (range_succ_nonempty j) h
      change ((range (j + 1)).sup' (range_succ_nonempty j) h) ^ 2 ≤ _
      rw [heq]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (h i)) hi₀
    calc
      ∑ j ∈ range (N + 1), (M.weight d (dyadic j) * g j) ^ 2
        = ∑ j ∈ range (N + 1), (M.weight d (dyadic j)) ^ 2 * (g j) ^ 2 := by
            refine sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ range (N + 1),
            (M.weight d (dyadic j)) ^ 2 * ∑ i ∈ range (j + 1), (h i) ^ 2 :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgj_sq j) (sq_nonneg _)
      _ = ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1),
            (if i ≤ j then (M.weight d (dyadic j)) ^ 2 * (h i) ^ 2 else 0) := by
            refine sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hf : (range (N + 1)).filter (fun i => i ≤ j) = range (j + 1) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hf]
      _ = ∑ i ∈ range (N + 1), ∑ j ∈ Finset.Icc i N,
            (M.weight d (dyadic j)) ^ 2 * (h i) ^ 2 := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [← Finset.sum_filter]
            have hf : (range (N + 1)).filter (fun j => i ≤ j) = Finset.Icc i N := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
            rw [hf]
      _ ≤ ∑ i ∈ range (N + 1),
            ((4 / 3) * (M.weight d (dyadic i)) ^ 2) * (h i) ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (sum_weight_dyadic_sq_le M d hp i N) (sq_nonneg _)
      _ = (4 / 3) * ∑ i ∈ range (N + 1), (M.weight d (dyadic i) * h i) ^ 2 := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun i _ => by ring
      _ ≤ (4 / 3) * (3 / 4) :=
            mul_le_mul_of_nonneg_left (h_sq N) (by positivity)
      _ = 1 := by norm_num

/-- **Universal Sharp General-Cost Optimal Transport Modulus Theorem**:
For `d ≥ 1` and `0 < a ≤ b` with `1 < a + d / 2`, there exist `0 < c₀ ≤ 1 ≤ C₀` depending only on
`(d, a, b)` such that for every frequency-dependent radial Fourier budget `M : Budget a b`:
1. Every pair `μ, ν` on the closed unit ball satisfying the angular RMS bound `M.Spherical μ ν 1`
   admits **one** coupling `γ` whose expected transport cost `∫ Φ(dist x y) dγ` is bounded by
   `costModulus M d ha C₀ Φ` simultaneously for **all** monotone costs `Φ : ℝ → ℝ` with `Φ 0 = 0`.
2. Conversely, for **every** monotone cost `Φ : ℝ → ℝ` with `Φ 0 = 0`, there exist `μ, ν` on the
   closed unit ball satisfying the **pointwise** Fourier bound `M.Pointwise μ ν` such that **every**
   coupling `η` of `μ` and `ν` satisfies `(1 / 2) * costModulus M d ha c₀ Φ ≤ ∫ Φ(dist x y) dη`. -/
theorem general_cost_modulus (d : ℕ) [NeZero d] (ha : 0 < a) (hb : a ≤ b)
    (hp : 1 < a + loss d) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ C₀ ∧ ∀ M : Budget a b,
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → M.Spherical μ ν 1 →
        ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
          γ.fst = μ ∧ γ.snd = ν ∧
          ∀ Φ : ℝ → ℝ, Monotone Φ → Φ 0 = 0 →
            Integrable (fun z => Φ (dist z.1 z.2)) γ ∧
            (∫ z, Φ (dist z.1 z.2) ∂γ) ≤ costModulus M d ha C₀ Φ) ∧
      (∀ Φ : ℝ → ℝ, Monotone Φ → Φ 0 = 0 →
        ∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
          ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
            η.fst = μ → η.snd = ν →
            Integrable (fun z => Φ (dist z.1 z.2)) η ∧
            (1 / 2 : ℝ) * costModulus M d ha c₀ Φ ≤ ∫ z, Φ (dist z.1 z.2) ∂η) := by
  obtain ⟨c, C, hc, hc1, h1C, hclass⟩ := classification d ha hb hp
  refine ⟨c / 2, C, by positivity, by linarith, h1C, fun M => ⟨?_, ?_⟩⟩
  · intro μ ν _ _ hμ hν hS
    obtain ⟨γ, hγ, hl, hr, hadm⟩ := (hclass M).1 μ ν hμ hν hS
    have : IsProbabilityMeasure γ := hγ
    have hA : Admissible M d dyadic (fun i => distTail γ (C * dyadic i)) :=
      hadm dyadic grid_dyadic
    refine ⟨γ, hγ, hl, hr, fun Φ hΦ hΦ0 => ?_⟩
    have hint : Integrable (fun z => Φ (dist z.1 z.2)) γ :=
      integrable_cost_of_inside hμ hν hl hr hΦ hΦ0
    refine ⟨hint, ?_⟩
    let k := criticalIndex M d ha
    have hC0 : 0 ≤ C := zero_le_one.trans h1C
    have hae_le : ∀ᵐ z ∂γ,
        Φ (dist z.1 z.2) ≤ Φ (2 * C * dyadic k) +
          ∑ i ∈ range k,
            ({w : Space d × Space d | C * dyadic i ≤ dist w.1 w.2}.indicator
              (fun _ => Φ (2 * C * dyadic i) - Φ (C * dyadic i)) z) := by
      filter_upwards [ae_dist_le_two hμ hν hl hr] with z hz
      exact monotone_telescope_upper hΦ hC0 (hz.trans (by linarith)) k
    have hint_rhs : Integrable (fun z => Φ (2 * C * dyadic k) +
        ∑ i ∈ range k,
          ({w : Space d × Space d | C * dyadic i ≤ dist w.1 w.2}.indicator
            (fun _ => Φ (2 * C * dyadic i) - Φ (C * dyadic i)) z)) γ :=
      (integrable_const _).add (integrable_finsetSum _ fun i _ => integrable_indicator_dist _ _)
    have hint_bound := integral_mono_ae hint hint_rhs hae_le
    rw [integral_add (integrable_const _)
      (integrable_finsetSum _ fun i _ => integrable_indicator_dist _ _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ (fun i _ => integrable_indicator_dist _ _)] at hint_bound
    have hsum_eq : ∑ i ∈ range k,
        (∫ z, ({w : Space d × Space d | C * dyadic i ≤ dist w.1 w.2}.indicator
          (fun _ => Φ (2 * C * dyadic i) - Φ (C * dyadic i)) z) ∂γ) =
        ∑ i ∈ range k,
          ((Φ (2 * C * dyadic i) - Φ (C * dyadic i)) / M.weight d (dyadic i)) *
            (M.weight d (dyadic i) * distTail γ (C * dyadic i)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [integral_indicator_dist]
      have hw_ne : M.weight d (dyadic i) ≠ 0 := (M.weight_pos d (dyadic_pos i)).ne'
      field_simp
    rw [hsum_eq] at hint_bound
    have hcs : ∑ i ∈ range k,
        ((Φ (2 * C * dyadic i) - Φ (C * dyadic i)) / M.weight d (dyadic i)) *
          (M.weight d (dyadic i) * distTail γ (C * dyadic i)) ≤
        √(∑ i ∈ range k,
          ((Φ (2 * C * dyadic i) - Φ (C * dyadic i)) / M.weight d (dyadic i)) ^ 2) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      have hmul := sum_mul_sq_le_sq_mul_sq (range k)
        (fun i => (Φ (2 * C * dyadic i) - Φ (C * dyadic i)) / M.weight d (dyadic i))
        (fun i => M.weight d (dyadic i) * distTail γ (C * dyadic i))
      have htail_sq : ∑ i ∈ range k,
          (M.weight d (dyadic i) * distTail γ (C * dyadic i)) ^ 2 ≤ 1 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ k)) (fun _ _ _ => sq_nonneg _)).trans (hA.square k)
      refine hmul.trans ?_
      simpa using mul_le_mul_of_nonneg_left htail_sq (sum_nonneg fun _ _ => sq_nonneg _)
    exact hint_bound.trans (by unfold costModulus; dsimp only; exact add_le_add_right hcs _)
  · intro Φ hΦ hΦ0
    let k := criticalIndex M d ha
    let c₀ := c / 2
    have hc₀_pos : 0 < c₀ := half_pos hc
    let δ := fun i : ℕ => Φ (2 * c₀ * dyadic i) - Φ (c₀ * dyadic i)
    have hδ_nn : ∀ i, 0 ≤ δ i := fun i =>
      sub_nonneg.mpr (hΦ (by have := mul_nonneg hc₀_pos.le (dyadic_pos i).le; linarith))
    let S := √(∑ i ∈ range k, (δ i / M.weight d (dyadic i)) ^ 2)
    let h_raw : ℕ → ℝ := fun i =>
      if i < k then
        if S = 0 then 0 else (1 / 2 : ℝ) * (δ i / (M.weight d (dyadic i)) ^ 2) / S
      else if i = k then (1 / 2 : ℝ)
      else 0
    have hh_nn : ∀ i, 0 ≤ h_raw i := by
      intro i
      unfold h_raw
      split_ifs with hik hS0 hik_eq
      · exact le_rfl
      · have hS_pos : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hS0)
        have hw : 0 < M.weight d (dyadic i) := M.weight_pos d (dyadic_pos i)
        have hδ := hδ_nn i
        positivity
      · norm_num
      · exact le_rfl
    have hh_unit : ∀ i, h_raw i ≤ 1 := by
      intro i
      unfold h_raw
      split_ifs with hik hS0 hik_eq
      · norm_num
      · have hS_pos : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hS0)
        have hw1 : 1 < M.weight d (dyadic i) := one_lt_weight_of_lt_criticalIndex hik
        have hw_pos : 0 < M.weight d (dyadic i) := zero_lt_one.trans hw1
        have hsingle : (δ i / M.weight d (dyadic i)) ^ 2 ≤ S ^ 2 := by
          rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
          exact Finset.single_le_sum (f := fun j => (δ j / M.weight d (dyadic j)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hik)
        have hle_S : δ i / M.weight d (dyadic i) ≤ S :=
          le_of_sq_le_sq hsingle hS_pos.le
        have hwh : M.weight d (dyadic i) * ((1 / 2 : ℝ) * (δ i / (M.weight d (dyadic i)) ^ 2) / S) ≤
            1 / 2 := by
          have heq : M.weight d (dyadic i) *
              ((1 / 2 : ℝ) * (δ i / (M.weight d (dyadic i)) ^ 2) / S) =
              (1 / 2 : ℝ) * ((δ i / M.weight d (dyadic i)) / S) := by
            have := hw_pos.ne'
            field_simp
          rw [heq]
          have hdiv1 : (δ i / M.weight d (dyadic i)) / S ≤ 1 := (div_le_one hS_pos).mpr hle_S
          linarith
        have hlt_wh : (1 / 2 : ℝ) * (δ i / (M.weight d (dyadic i)) ^ 2) / S ≤
            M.weight d (dyadic i) * ((1 / 2 : ℝ) * (δ i / (M.weight d (dyadic i)) ^ 2) / S) := by
          have h_pos : 0 ≤ (1 / 2 : ℝ) * (δ i / (M.weight d (dyadic i)) ^ 2) / S := by
            have hδ := hδ_nn i
            positivity
          exact le_mul_of_one_le_left h_pos hw1.le
        linarith
      · norm_num
      · norm_num
    have hh_sq : ∀ N, ∑ i ∈ range (N + 1), (M.weight d (dyadic i) * h_raw i) ^ 2 ≤ 3 / 4 := by
      intro N
      have hsub : ∑ i ∈ range (N + 1), (M.weight d (dyadic i) * h_raw i) ^ 2 ≤
          ∑ i ∈ range (max (N + 1) (k + 1)), (M.weight d (dyadic i) * h_raw i) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
          (fun _ _ _ => sq_nonneg _)
      refine hsub.trans ?_
      let M_top := max (N + 1) (k + 1)
      have hk_lt : k < M_top := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)
      have hsplit : ∑ i ∈ range M_top, (M.weight d (dyadic i) * h_raw i) ^ 2 =
          ∑ i ∈ range k, (M.weight d (dyadic i) * h_raw i) ^ 2 +
            (M.weight d (dyadic k) * h_raw k) ^ 2 := by
        have hzero_above : ∀ i ∈ Finset.Ico (k + 1) M_top,
            (M.weight d (dyadic i) * h_raw i) ^ 2 = 0 := by
          intro i hi
          rw [Finset.mem_Ico] at hi
          have h1 : ¬ i < k := by omega
          have h2 : i ≠ k := by omega
          simp [h_raw, h1, h2]
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ M_top),
          Finset.sum_eq_zero hzero_above, add_zero, sum_range_succ]
      rw [hsplit]
      have hfirst : ∑ i ∈ range k, (M.weight d (dyadic i) * h_raw i) ^ 2 ≤ 1 / 4 := by
        by_cases hS0 : S = 0
        · have hz : ∀ i ∈ range k, (M.weight d (dyadic i) * h_raw i) ^ 2 = 0 := by
            intro i hi; rw [Finset.mem_range] at hi; simp [h_raw, hi, hS0]
          rw [Finset.sum_eq_zero hz]
          norm_num
        · have hrew : ∑ i ∈ range k, (M.weight d (dyadic i) * h_raw i) ^ 2 =
              ((1 / 4 : ℝ) / S ^ 2) * ∑ i ∈ range k, (δ i / M.weight d (dyadic i)) ^ 2 := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            simp only [h_raw, hi, ↓reduceIte, hS0]
            have hw_ne : M.weight d (dyadic i) ≠ 0 := (M.weight_pos d (dyadic_pos i)).ne'
            have hS_ne : S ≠ 0 := hS0
            field_simp
            ring
          rw [hrew, ← show S ^ 2 = ∑ i ∈ range k, (δ i / M.weight d (dyadic i)) ^ 2 from
            Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
          have hS2_ne : S ^ 2 ≠ 0 := pow_ne_zero 2 hS0
          field_simp
          linarith
      have hsecond : (M.weight d (dyadic k) * h_raw k) ^ 2 ≤ 1 / 4 := by
        have hwk : M.weight d (dyadic k) ≤ 1 := weight_criticalIndex_le_one M d ha
        have hhk : h_raw k = 1 / 2 := by simp [h_raw]
        rw [hhk]
        have hprod : M.weight d (dyadic k) * (1 / 2 : ℝ) ≤ 1 / 2 := by linarith
        have hnn_p : 0 ≤ M.weight d (dyadic k) * (1 / 2 : ℝ) :=
          mul_nonneg (M.weight_pos d (dyadic_pos k)).le (by norm_num)
        nlinarith
      linarith
    obtain ⟨hAdm, hg_ge⟩ := runningMax_admissible M d hp hh_nn hh_unit hh_sq
    let g := fun j : ℕ => (range (j + 1)).sup' (range_succ_nonempty j) h_raw
    obtain ⟨μ, ν, hμ_prob, hν_prob, hμ_in, hν_in, hpt, γ, hγ_prob, hγ_l, hγ_r, hreal⟩ :=
      (hclass M).2 dyadic g grid_dyadic hAdm
    have : IsProbabilityMeasure μ := hμ_prob
    have : IsProbabilityMeasure ν := hν_prob
    refine ⟨μ, ν, hμ_prob, hν_prob, hμ_in, hν_in, hpt, fun η hη hη_l hη_r => ?_⟩
    have : IsProbabilityMeasure η := hη
    have hint_η : Integrable (fun z => Φ (dist z.1 z.2)) η :=
      integrable_cost_of_inside hμ_in hν_in hη_l hη_r hΦ hΦ0
    refine ⟨hint_η, ?_⟩
    have htele : ∀ z : Space d × Space d,
        ({w : Space d × Space d | 2 * c₀ * dyadic k ≤ dist w.1 w.2}.indicator
            (fun _ => Φ (2 * c₀ * dyadic k)) z) +
          ∑ i ∈ range k,
            ({w : Space d × Space d | 2 * c₀ * dyadic i ≤ dist w.1 w.2}.indicator
              (fun _ => δ i) z) ≤ Φ (dist z.1 z.2) :=
      fun z => monotone_telescope_lower hΦ hΦ0 hc₀_pos.le z k
    have hint_lhs : Integrable (fun z =>
        ({w : Space d × Space d | 2 * c₀ * dyadic k ≤ dist w.1 w.2}.indicator
            (fun _ => Φ (2 * c₀ * dyadic k)) z) +
          ∑ i ∈ range k,
            ({w : Space d × Space d | 2 * c₀ * dyadic i ≤ dist w.1 w.2}.indicator
              (fun _ => δ i) z)) η :=
      (integrable_indicator_dist _ _).add
        (integrable_finsetSum _ fun i _ => integrable_indicator_dist _ _)
    have hint_le := integral_mono hint_lhs hint_η htele
    rw [integral_add (integrable_indicator_dist _ _)
      (integrable_finsetSum _ fun i _ => integrable_indicator_dist _ _),
      integral_indicator_dist,
      integral_finsetSum _ (fun i _ => integrable_indicator_dist _ _)] at hint_le
    have hsum_lhs :
        ∑ i ∈ range k,
          (∫ z, ({w : Space d × Space d | 2 * c₀ * dyadic i ≤ dist w.1 w.2}.indicator
            (fun _ => δ i) z) ∂η) =
        ∑ i ∈ range k, δ i * distTail η (c * dyadic i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [integral_indicator_dist]
      have h2c : 2 * c₀ = c := by unfold c₀; ring
      rw [h2c]
    have h2ck : 2 * c₀ * dyadic k = c * dyadic k := by unfold c₀; ring
    rw [hsum_lhs, h2ck] at hint_le
    have hleast_i : ∀ i, g i ≤ distTail η (c * dyadic i) := by
      intro i
      rw [← hreal.exact i]
      exact hreal.least η hη (hη_l.trans hγ_l.symm) (hη_r.trans hγ_r.symm) (c * dyadic i)
    have hΦk_nn : 0 ≤ Φ (c * dyadic k) := by
      rw [← hΦ0]; exact hΦ (mul_nonneg hc.le (dyadic_pos k).le)
    have hfirst_ge : (1 / 2 : ℝ) * Φ (2 * c₀ * dyadic k) ≤
        Φ (c * dyadic k) * distTail η (c * dyadic k) := by
      rw [h2ck, mul_comm (1 / 2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ hΦk_nn
      have hgk : (1 / 2 : ℝ) ≤ g k := by
        have hhk : h_raw k = 1 / 2 := by simp [h_raw]
        rw [← hhk]
        exact hg_ge k
      exact hgk.trans (hleast_i k)
    have hsecond_ge : (1 / 2 : ℝ) * S ≤ ∑ i ∈ range k, δ i * distTail η (c * dyadic i) := by
      have hstep1 : ∑ i ∈ range k, δ i * h_raw i ≤
          ∑ i ∈ range k, δ i * distTail η (c * dyadic i) :=
        sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left ((hg_ge i).trans (hleast_i i)) (hδ_nn i)
      refine le_trans ?_ hstep1
      by_cases hS0 : S = 0
      · rw [hS0, mul_zero]
        exact sum_nonneg fun i _ => mul_nonneg (hδ_nn i) (hh_nn i)
      · have hrew : ∑ i ∈ range k, δ i * h_raw i =
            ((1 / 2 : ℝ) / S) * ∑ i ∈ range k, (δ i / M.weight d (dyadic i)) ^ 2 := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          simp only [h_raw, hi, ↓reduceIte, hS0]
          have hw_ne : M.weight d (dyadic i) ≠ 0 := (M.weight_pos d (dyadic_pos i)).ne'
          field_simp
        rw [hrew, ← show S ^ 2 = ∑ i ∈ range k, (δ i / M.weight d (dyadic i)) ^ 2 from
          Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        have hS_ne : S ≠ 0 := hS0
        apply le_of_eq
        field_simp
    have hmod_eq : (1 / 2 : ℝ) * costModulus M d ha c₀ Φ =
        (1 / 2 : ℝ) * Φ (2 * c₀ * dyadic k) + (1 / 2 : ℝ) * S := by
      unfold costModulus S δ k
      ring
    linarith [hint_le, hfirst_ge, hsecond_ge, hmod_eq]

/-! ### Scale equivalence for doubling monotone costs (`costModulus M d ha 1 Φ`) -/

lemma doubling_pow_le {Φ : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hdbl : ∀ r > 0, Φ (2 * r) ≤ A * Φ r) (L : ℕ) {r : ℝ} (hr : 0 < r) :
    Φ ((2 : ℝ) ^ L * r) ≤ A ^ L * Φ r := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h2 : (2 : ℝ) ^ (L + 1) * r = 2 * ((2 : ℝ) ^ L * r) := by ring
    rw [h2, pow_succ']
    have hpos : 0 < (2 : ℝ) ^ L * r := by positivity
    exact (hdbl _ hpos).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hA)

lemma telescope_dyadic_sum (Φ : ℝ → ℝ) (s : ℝ) (m n : ℕ) :
    Φ (2 * s * dyadic m) - Φ (2 * s * dyadic (m + n)) =
      ∑ r ∈ range n, (Φ (2 * s * dyadic (m + r)) - Φ (s * dyadic (m + r))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have hstep : 2 * s * dyadic (m + (n + 1)) = s * dyadic (m + n) := by
      rw [← Nat.add_assoc, dyadic_succ]
      ring
    rw [hstep]
    ring

lemma costModulus_scale_le (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) (hb : a ≤ b)
    (hp : 1 < a + loss d) {s₁ s₂ A : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂)
    {L : ℕ} (h2L : s₂ ≤ (2 : ℝ) ^ L * s₁) (hA1 : 1 ≤ A)
    {Φ : ℝ → ℝ} (hΦ : Monotone Φ) (hΦ0 : Φ 0 = 0)
    (hdbl : ∀ r > 0, Φ (2 * r) ≤ A * Φ r) :
    let q := b + loss d
    let K := A ^ L + √(((L : ℝ) * (2 * ((2 : ℝ) ^ L) ^ q * A ^ L) ^ 2 +
      (((2 : ℝ) ^ L) ^ q) ^ 2 * ((L : ℝ) + 1) ^ 2))
    costModulus M d ha s₂ Φ ≤ K * costModulus M d ha s₁ Φ := by
  intro q K
  let k := criticalIndex M d ha
  let Mod₁ := costModulus M d ha s₁ Φ
  have hMod₁_nn : 0 ≤ Mod₁ := costModulus_nonneg M d ha hs₁.le hΦ hΦ0
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hq_pos : 0 < q := lt_of_lt_of_le (zero_lt_one.trans hp) (add_le_add_left hb _)
  -- 1. Threshold term at scale `k`
  have h_thresh : Φ (2 * s₂ * dyadic k) ≤ A ^ L * Mod₁ := by
    have hle1 : Φ (2 * s₂ * dyadic k) ≤ Φ ((2 : ℝ) ^ L * (2 * s₁ * dyadic k)) := by
      apply hΦ
      have hd_nn : 0 ≤ dyadic k := (dyadic_pos k).le
      nlinarith
    have hle2 : Φ ((2 : ℝ) ^ L * (2 * s₁ * dyadic k)) ≤ A ^ L * Φ (2 * s₁ * dyadic k) :=
      doubling_pow_le hA0 hdbl L (by have := dyadic_pos k; positivity)
    have hle3 : Φ (2 * s₁ * dyadic k) ≤ Mod₁ := by
      unfold Mod₁ costModulus
      linarith [Real.sqrt_nonneg
        (∑ i ∈ range k, ((Φ (2 * s₁ * dyadic i) - Φ (s₁ * dyadic i)) / M.weight d (dyadic i)) ^ 2)]
    exact (hle1.trans hle2).trans (mul_le_mul_of_nonneg_left hle3 (by positivity))
  -- 2. Macroscopic bound `Φ (2 * s₁) / w₀ ≤ 2 * Mod₁` whenever `1 ≤ k`
  have h_top_div_w0 : 1 ≤ k → Φ (2 * s₁) / M.weight d (dyadic 0) ≤ 2 * Mod₁ := by
    intro hk1
    have hw0_gt1 : 1 < M.weight d (dyadic 0) :=
      one_lt_weight_of_lt_criticalIndex (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hw0_pos : 0 < M.weight d (dyadic 0) := zero_lt_one.trans hw0_gt1
    have htele0 := telescope_dyadic_sum Φ s₁ 0 k
    simp only [Nat.zero_add, dyadic_zero, mul_one] at htele0
    have hΦ_eq : Φ (2 * s₁) = Φ (2 * s₁ * dyadic k) +
        ∑ r ∈ range k, (Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) := by
      linarith
    have hsum_cs :
        ∑ r ∈ range k, (Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) ≤
          2 * M.weight d (dyadic 0) *
            √(∑ r ∈ range k,
              ((Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) / M.weight d (dyadic r)) ^ 2) := by
      have hrew : ∑ r ∈ range k, (Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) =
          ∑ r ∈ range k,
            ((Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) / M.weight d (dyadic r)) *
              M.weight d (dyadic r) := by
        refine sum_congr rfl fun r _ => ?_
        have hw_ne : M.weight d (dyadic r) ≠ 0 := (M.weight_pos d (dyadic_pos r)).ne'
        field_simp
      rw [hrew]
      apply le_of_sq_le_sq _ (by positivity)
      have hcs := sum_mul_sq_le_sq_mul_sq (range k)
        (fun r => (Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) / M.weight d (dyadic r))
        (fun r => M.weight d (dyadic r))
      refine hcs.trans ?_
      have hw_sum : ∑ r ∈ range k, (M.weight d (dyadic r)) ^ 2 ≤
          4 * (M.weight d (dyadic 0)) ^ 2 := by
        have hIcc : range k = Finset.Icc 0 (k - 1) := by
          ext r; simp only [Finset.mem_range, Finset.mem_Icc]; omega
        rw [hIcc]
        refine (sum_weight_dyadic_sq_le M d hp 0 (k - 1)).trans ?_
        have hnn : 0 ≤ (M.weight d (dyadic 0)) ^ 2 := sq_nonneg _
        linarith
      have hS_sq := Real.sq_sqrt (sum_nonneg fun r (_ : r ∈ range k) =>
        sq_nonneg ((Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) / M.weight d (dyadic r)))
      calc
        (∑ r ∈ range k,
            ((Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) / M.weight d (dyadic r)) ^ 2) *
          ∑ r ∈ range k, (M.weight d (dyadic r)) ^ 2
          ≤ (∑ r ∈ range k,
              ((Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) / M.weight d (dyadic r)) ^ 2) *
            (4 * (M.weight d (dyadic 0)) ^ 2) :=
            mul_le_mul_of_nonneg_left hw_sum (sum_nonneg fun _ _ => sq_nonneg _)
        _ = (2 * M.weight d (dyadic 0) *
              √(∑ r ∈ range k,
                ((Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) / M.weight d (dyadic r)) ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, hS_sq]
            ring
    rw [hΦ_eq, add_div]
    have h1_div : Φ (2 * s₁ * dyadic k) / M.weight d (dyadic 0) ≤ Φ (2 * s₁ * dyadic k) := by
      have hΦ_nn : 0 ≤ Φ (2 * s₁ * dyadic k) := by
        rw [← hΦ0]; exact hΦ (by have := dyadic_pos k; positivity)
      exact div_le_self hΦ_nn hw0_gt1.le
    have h2_div : (∑ r ∈ range k, (Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r))) /
        M.weight d (dyadic 0) ≤
        2 * √(∑ r ∈ range k,
          ((Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) / M.weight d (dyadic r)) ^ 2) := by
      rw [div_le_iff₀ hw0_pos]
      linarith
    have hMod_def : Mod₁ = Φ (2 * s₁ * dyadic k) +
        √(∑ r ∈ range k,
          ((Φ (2 * s₁ * dyadic r) - Φ (s₁ * dyadic r)) / M.weight d (dyadic r)) ^ 2) := rfl
    have hΦk_nn : 0 ≤ Φ (2 * s₁ * dyadic k) := by
      rw [← hΦ0]; exact hΦ (by have := dyadic_pos k; positivity)
    linarith
  -- 3. Sum of squares bound across `0 ≤ i < k`
  let δ₁ := fun i : ℕ => Φ (2 * s₁ * dyadic i) - Φ (s₁ * dyadic i)
  let δ₂ := fun i : ℕ => Φ (2 * s₂ * dyadic i) - Φ (s₂ * dyadic i)
  have hδ₁_nn : ∀ i, 0 ≤ δ₁ i := fun i =>
    sub_nonneg.mpr (hΦ (by have := mul_nonneg hs₁.le (dyadic_pos i).le; linarith))
  have hδ₂_nn : ∀ i, 0 ≤ δ₂ i := fun i =>
    sub_nonneg.mpr (hΦ (by have := mul_nonneg (hs₁.le.trans h12) (dyadic_pos i).le; linarith))
  have h_sum_sq :
      ∑ i ∈ range k, (δ₂ i / M.weight d (dyadic i)) ^ 2 ≤
        ((L : ℝ) * (2 * ((2 : ℝ) ^ L) ^ q * A ^ L) ^ 2 +
          (((2 : ℝ) ^ L) ^ q) ^ 2 * ((L : ℝ) + 1) ^ 2) * Mod₁ ^ 2 := by
    have hpart : range k = (range k).filter (· < L) ∪ (range k).filter (fun i => L ≤ i) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hdisj : Disjoint ((range k).filter (· < L)) ((range k).filter (fun i => L ≤ i)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]
    -- Part A: `i < L`
    have h_low : ∑ i ∈ (range k).filter (· < L), (δ₂ i / M.weight d (dyadic i)) ^ 2 ≤
        (L : ℝ) * (2 * ((2 : ℝ) ^ L) ^ q * A ^ L) ^ 2 * Mod₁ ^ 2 := by
      by_cases hk0 : k = 0
      · simp [hk0]; positivity
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have htop := h_top_div_w0 hk1
        have hterm_low : ∀ i ∈ (range k).filter (· < L),
            (δ₂ i / M.weight d (dyadic i)) ^ 2 ≤
              (2 * ((2 : ℝ) ^ L) ^ q * A ^ L) ^ 2 * Mod₁ ^ 2 := by
          intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          have h_num : δ₂ i ≤ A ^ L * Φ (2 * s₁) := by
            have h1 : δ₂ i ≤ Φ (2 * s₂ * dyadic i) := by
              unfold δ₂
              have hΦ_nn : 0 ≤ Φ (s₂ * dyadic i) := by
                rw [← hΦ0]
                exact hΦ (mul_nonneg (hs₁.le.trans h12) (dyadic_pos i).le)
              linarith
            have h2 : Φ (2 * s₂ * dyadic i) ≤ Φ ((2 : ℝ) ^ L * (2 * s₁)) := by
              apply hΦ
              have hd1 : dyadic i ≤ 1 := dyadic_le_one i
              have hs₂_pos : 0 ≤ 2 * s₂ := by linarith
              have hstep1 : 2 * s₂ * dyadic i ≤ 2 * s₂ := mul_le_of_le_one_right hs₂_pos hd1
              nlinarith
            exact (h1.trans h2).trans (doubling_pow_le hA0 hdbl L (by positivity))
          have hw_up := weight_dyadic_upper M d (Nat.zero_le i)
          rw [Nat.sub_zero] at hw_up
          have hpow_le : ((2 : ℝ) ^ i) ^ q ≤ ((2 : ℝ) ^ L) ^ q :=
            Real.rpow_le_rpow (by positivity)
              (pow_le_pow_right₀ (by norm_num) hi.2.le) hq_pos.le
          have hw0_le : M.weight d (dyadic 0) ≤ ((2 : ℝ) ^ L) ^ q * M.weight d (dyadic i) :=
            hw_up.trans (mul_le_mul_of_nonneg_right hpow_le (M.weight_pos d (dyadic_pos i)).le)
          have hdiv_le : δ₂ i / M.weight d (dyadic i) ≤
              2 * ((2 : ℝ) ^ L) ^ q * A ^ L * Mod₁ := by
            have hwi_pos : 0 < M.weight d (dyadic i) := M.weight_pos d (dyadic_pos i)
            have hw0_pos : 0 < M.weight d (dyadic 0) := M.weight_pos d (dyadic_pos 0)
            have h1 : δ₂ i / M.weight d (dyadic i) ≤
                (A ^ L * Φ (2 * s₁)) / M.weight d (dyadic i) :=
              div_le_div_of_nonneg_right h_num hwi_pos.le
            have h2 : (A ^ L * Φ (2 * s₁)) / M.weight d (dyadic i) ≤
                ((2 : ℝ) ^ L) ^ q * A ^ L * (Φ (2 * s₁) / M.weight d (dyadic 0)) := by
              rw [div_le_iff₀ hwi_pos]
              have hΦ_nn : 0 ≤ Φ (2 * s₁) := by rw [← hΦ0]; exact hΦ (by positivity)
              have hmul_w := mul_le_mul_of_nonneg_left hw0_le
                (mul_nonneg (by positivity : 0 ≤ A ^ L) (div_nonneg hΦ_nn hw0_pos.le))
              have hw0_ne : M.weight d (dyadic 0) ≠ 0 := hw0_pos.ne'
              calc
                A ^ L * Φ (2 * s₁)
                  = (A ^ L * (Φ (2 * s₁) / M.weight d (dyadic 0))) * M.weight d (dyadic 0) := by
                    field_simp
                _ ≤ (A ^ L * (Φ (2 * s₁) / M.weight d (dyadic 0))) *
                      (((2 : ℝ) ^ L) ^ q * M.weight d (dyadic i)) := hmul_w
                _ = ((2 : ℝ) ^ L) ^ q * A ^ L * (Φ (2 * s₁) / M.weight d (dyadic 0)) *
                      M.weight d (dyadic i) := by ring
            refine (h1.trans h2).trans ?_
            have := mul_le_mul_of_nonneg_left htop
              (by positivity : 0 ≤ ((2 : ℝ) ^ L) ^ q * A ^ L)
            linarith
          have hnn_lhs : 0 ≤ δ₂ i / M.weight d (dyadic i) :=
            div_nonneg (hδ₂_nn i) (M.weight_pos d (dyadic_pos i)).le
          have hsq := pow_le_pow_left₀ hnn_lhs hdiv_le 2
          refine hsq.trans_eq (by ring)
        refine (sum_le_sum hterm_low).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg Mod₁)
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hcard : ((range k).filter (· < L)).card ≤ L := by
          have hsub : (range k).filter (· < L) ⊆ range L := by
            intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range L)
        exact_mod_cast hcard
    -- Part B: `L ≤ i < k`
    have h_high : ∑ i ∈ (range k).filter (fun i => L ≤ i), (δ₂ i / M.weight d (dyadic i)) ^ 2 ≤
        (((2 : ℝ) ^ L) ^ q) ^ 2 * ((L : ℝ) + 1) ^ 2 * Mod₁ ^ 2 := by
      have hterm_high : ∀ i ∈ (range k).filter (fun i => L ≤ i),
          (δ₂ i / M.weight d (dyadic i)) ^ 2 ≤
            (((2 : ℝ) ^ L) ^ q) ^ 2 * ((L : ℝ) + 1) *
              ∑ r ∈ range (L + 1), (δ₁ (i - r) / M.weight d (dyadic (i - r))) ^ 2 := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        have h_num_le : δ₂ i ≤ ∑ r ∈ range (L + 1), δ₁ (i - r) := by
          have hleft : Φ (s₁ * dyadic i) ≤ Φ (s₂ * dyadic i) :=
            hΦ (mul_le_mul_of_nonneg_right h12 (dyadic_pos i).le)
          have hright : Φ (2 * s₂ * dyadic i) ≤ Φ (2 * s₁ * dyadic (i - L)) := by
            apply hΦ
            have hdy : (2 : ℝ) ^ L * dyadic i = dyadic (i - L) := by
              rw [← dyadic_sub_mul hi.2]
              unfold dyadic
              have hcancel : (2 : ℝ) ^ L * (2 : ℝ)⁻¹ ^ L = 1 := by
                rw [← mul_pow]; norm_num
              linear_combination ((2 : ℝ)⁻¹ ^ (i - L)) * hcancel
            calc
              2 * s₂ * dyadic i ≤ 2 * ((2 : ℝ) ^ L * s₁) * dyadic i := by
                have := (dyadic_pos i).le; nlinarith
              _ = 2 * s₁ * ((2 : ℝ) ^ L * dyadic i) := by ring
              _ = 2 * s₁ * dyadic (i - L) := by rw [hdy]
          have htele_i := telescope_dyadic_sum Φ s₁ (i - L) (L + 1)
          have hstep_end : 2 * s₁ * dyadic ((i - L) + (L + 1)) = s₁ * dyadic i := by
            have hidx : (i - L) + (L + 1) = i + 1 := by omega
            rw [hidx, dyadic_succ]
            ring
          rw [hstep_end] at htele_i
          have hsum_rev : ∑ s ∈ range (L + 1), δ₁ ((i - L) + s) =
              ∑ r ∈ range (L + 1), δ₁ (i - r) := by
            refine Finset.sum_bij (fun s _ => L - s) ?_ ?_ ?_ ?_
            · intro s hs; rw [Finset.mem_range] at hs ⊢; omega
            · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_range] at hs₁ hs₂; omega
            · intro r hr; rw [Finset.mem_range] at hr; refine ⟨L - r, ?_, by omega⟩
              rw [Finset.mem_range]; omega
            · intro s hs; rw [Finset.mem_range] at hs
              have hidx : (i - L) + s = i - (L - s) := by omega
              rw [hidx]
          unfold δ₂
          have h1 : Φ (2 * s₂ * dyadic i) - Φ (s₂ * dyadic i) ≤
              Φ (2 * s₁ * dyadic (i - L)) - Φ (s₁ * dyadic i) := by linarith
          exact h1.trans_eq (htele_i.trans hsum_rev)
        have h_div_le : δ₂ i / M.weight d (dyadic i) ≤
            ((2 : ℝ) ^ L) ^ q * ∑ r ∈ range (L + 1), (δ₁ (i - r) / M.weight d (dyadic (i - r))) := by
          have hwi_pos : 0 < M.weight d (dyadic i) := M.weight_pos d (dyadic_pos i)
          refine (div_le_div_of_nonneg_right h_num_le hwi_pos.le).trans ?_
          rw [Finset.sum_div, Finset.mul_sum]
          refine sum_le_sum fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hir : i - r ≤ i := Nat.sub_le i r
          have hw_up := weight_dyadic_upper M d hir
          have hsub_eq : i - (i - r) = r := by omega
          rw [hsub_eq] at hw_up
          have hpow_le : ((2 : ℝ) ^ r) ^ q ≤ ((2 : ℝ) ^ L) ^ q :=
            Real.rpow_le_rpow (by positivity)
              (pow_le_pow_right₀ (by norm_num) (by omega : r ≤ L)) hq_pos.le
          have hwir_le : M.weight d (dyadic (i - r)) ≤
              ((2 : ℝ) ^ L) ^ q * M.weight d (dyadic i) :=
            hw_up.trans (mul_le_mul_of_nonneg_right hpow_le hwi_pos.le)
          have hwir_pos : 0 < M.weight d (dyadic (i - r)) :=
            M.weight_pos d (dyadic_pos (i - r))
          rw [div_le_iff₀ hwi_pos]
          have hmul_w := mul_le_mul_of_nonneg_left hwir_le
            (div_nonneg (hδ₁_nn (i - r)) hwir_pos.le)
          have hwir_ne : M.weight d (dyadic (i - r)) ≠ 0 := hwir_pos.ne'
          calc
            δ₁ (i - r)
              = (δ₁ (i - r) / M.weight d (dyadic (i - r))) * M.weight d (dyadic (i - r)) := by
                field_simp
            _ ≤ (δ₁ (i - r) / M.weight d (dyadic (i - r))) *
                  (((2 : ℝ) ^ L) ^ q * M.weight d (dyadic i)) := hmul_w
            _ = ((2 : ℝ) ^ L) ^ q * (δ₁ (i - r) / M.weight d (dyadic (i - r))) *
                  M.weight d (dyadic i) := by ring
        have hnn_lhs : 0 ≤ δ₂ i / M.weight d (dyadic i) :=
          div_nonneg (hδ₂_nn i) (M.weight_pos d (dyadic_pos i)).le
        have hsq := pow_le_pow_left₀ hnn_lhs h_div_le 2
        rw [mul_pow] at hsq
        refine hsq.trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hcs := sum_mul_sq_le_sq_mul_sq (range (L + 1))
          (fun r => δ₁ (i - r) / M.weight d (dyadic (i - r))) (fun _ => (1 : ℝ))
        simpa [Finset.sum_const, mul_comm ((L : ℝ) + 1)] using hcs
      refine (sum_le_sum hterm_high).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h_each_r : ∀ r ∈ range (L + 1),
          ∑ i ∈ (range k).filter (fun i => L ≤ i),
            (δ₁ (i - r) / M.weight d (dyadic (i - r))) ^ 2 ≤ Mod₁ ^ 2 := by
        intro r hr
        rw [Finset.mem_range] at hr
        have himg : ∑ i ∈ (range k).filter (fun i => L ≤ i),
            (δ₁ (i - r) / M.weight d (dyadic (i - r))) ^ 2 =
            ∑ m ∈ ((range k).filter (fun i => L ≤ i)).image (fun i => i - r),
              (δ₁ m / M.weight d (dyadic m)) ^ 2 := by
          rw [Finset.sum_image]
          intro i₁ hi₁ i₂ hi₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
          omega
        rw [himg]
        have hsub : ((range k).filter (fun i => L ≤ i)).image (fun i => i - r) ⊆ range k := by
          intro m hm
          rw [Finset.mem_image] at hm
          rcases hm with ⟨i, hi, rfl⟩
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_range]; omega
        have hS1_le : √(∑ m ∈ range k, (δ₁ m / M.weight d (dyadic m)) ^ 2) ≤ Mod₁ := by
          unfold Mod₁ costModulus
          have hΦk_nn : 0 ≤ Φ (2 * s₁ * dyadic k) := by
            rw [← hΦ0]; exact hΦ (by have := dyadic_pos k; positivity)
          linarith
        have hS1_sq : ∑ m ∈ range k, (δ₁ m / M.weight d (dyadic m)) ^ 2 ≤ Mod₁ ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hS1_le 2
          rwa [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at this
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hS1_sq
      have hsum_r : ∑ x ∈ range (L + 1), ∑ y ∈ (range k).filter (fun i => L ≤ i),
          (δ₁ (y - x) / M.weight d (dyadic (y - x))) ^ 2 ≤ ((L : ℝ) + 1) * Mod₁ ^ 2 :=
        (sum_le_sum h_each_r).trans_eq (by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
      calc
        (((2 : ℝ) ^ L) ^ q) ^ 2 * ((L : ℝ) + 1) *
          ∑ x ∈ range (L + 1), ∑ y ∈ (range k).filter (fun i => L ≤ i),
            (δ₁ (y - x) / M.weight d (dyadic (y - x))) ^ 2
          ≤ (((2 : ℝ) ^ L) ^ q) ^ 2 * ((L : ℝ) + 1) * (((L : ℝ) + 1) * Mod₁ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_r (by positivity)
        _ = (((2 : ℝ) ^ L) ^ q) ^ 2 * ((L : ℝ) + 1) ^ 2 * Mod₁ ^ 2 := by ring
    linarith
  -- 4. Combine threshold and `√` sum of squares
  have h_sqrt : √(∑ i ∈ range k, (δ₂ i / M.weight d (dyadic i)) ^ 2) ≤
      √((L : ℝ) * (2 * ((2 : ℝ) ^ L) ^ q * A ^ L) ^ 2 +
        (((2 : ℝ) ^ L) ^ q) ^ 2 * ((L : ℝ) + 1) ^ 2) * Mod₁ := by
    refine (Real.sqrt_le_sqrt h_sum_sq).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hMod₁_nn]
  unfold costModulus K
  change Φ (2 * s₂ * dyadic k) + √(∑ i ∈ range k, (δ₂ i / M.weight d (dyadic i)) ^ 2) ≤
    (A ^ L + √((L : ℝ) * (2 * ((2 : ℝ) ^ L) ^ q * A ^ L) ^ 2 +
      (((2 : ℝ) ^ L) ^ q) ^ 2 * ((L : ℝ) + 1) ^ 2)) * Mod₁
  linarith

/-- **Scale-Free Sharp Optimal Transport Modulus Theorem for All Doubling Monotone Costs**:
For `d ≥ 1`, `0 < a ≤ b` (`1 < a + d / 2`), and doubling constant `A ≥ 1`, there exist
`0 < c_* ≤ C_*` depending **only** on `(d, a, b, A)` such that for **every** frequency-dependent
Fourier budget `M : Budget a b`:
1. Every pair `μ, ν` on the unit ball satisfying `M.Spherical μ ν 1` admits **one** coupling `γ`
   such that for **every** `A`-doubling monotone cost `Φ` (`Φ 0 = 0`, `∀ r > 0, Φ(2r) ≤ A Φ(r)`),
   `∫ Φ(dist x y) dγ ≤ C_* * costModulus M d ha 1 Φ`.
2. Conversely, for **every** `A`-doubling monotone cost `Φ`, there exist `μ, ν` on the unit ball
   satisfying `M.Pointwise μ ν` such that **every** coupling `η` of `μ` and `ν` satisfies
   `c_* * costModulus M d ha 1 Φ ≤ ∫ Φ(dist x y) dη`. -/
theorem doubling_cost_sharp_modulus (d : ℕ) [NeZero d] (ha : 0 < a) (hb : a ≤ b)
    (hp : 1 < a + loss d) {A : ℝ} (hA : 1 ≤ A) :
    ∃ c_star C_star : ℝ, 0 < c_star ∧ c_star ≤ C_star ∧ ∀ M : Budget a b,
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → M.Spherical μ ν 1 →
        ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
          γ.fst = μ ∧ γ.snd = ν ∧
          ∀ Φ : ℝ → ℝ, Monotone Φ → Φ 0 = 0 → (∀ r > 0, Φ (2 * r) ≤ A * Φ r) →
            Integrable (fun z => Φ (dist z.1 z.2)) γ ∧
            (∫ z, Φ (dist z.1 z.2) ∂γ) ≤ C_star * costModulus M d ha 1 Φ) ∧
      (∀ Φ : ℝ → ℝ, Monotone Φ → Φ 0 = 0 → (∀ r > 0, Φ (2 * r) ≤ A * Φ r) →
        ∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
          ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
            η.fst = μ → η.snd = ν →
            Integrable (fun z => Φ (dist z.1 z.2)) η ∧
            c_star * costModulus M d ha 1 Φ ≤ ∫ z, Φ (dist z.1 z.2) ∂η) := by
  obtain ⟨c₀, C₀, hc₀_pos, hc₀_le1, h1_leC₀, hgen⟩ := general_cost_modulus d ha hb hp
  obtain ⟨L_up, hL_up⟩ : ∃ L : ℕ, C₀ ≤ (2 : ℝ) ^ L * 1 := by
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt C₀ (by norm_num : (1 : ℝ) < 2)
    exact ⟨L, by linarith⟩
  obtain ⟨L_low, hL_low⟩ : ∃ L : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ L * c₀ := by
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / c₀) (by norm_num : (1 : ℝ) < 2)
    refine ⟨L, ?_⟩
    have := mul_lt_mul_of_pos_right hL hc₀_pos
    rw [div_mul_cancel₀ _ hc₀_pos.ne'] at this
    exact this.le
  let q := b + loss d
  let K_up := A ^ L_up + √(((L_up : ℝ) * (2 * ((2 : ℝ) ^ L_up) ^ q * A ^ L_up) ^ 2 +
    (((2 : ℝ) ^ L_up) ^ q) ^ 2 * ((L_up : ℝ) + 1) ^ 2))
  let K_low := A ^ L_low + √(((L_low : ℝ) * (2 * ((2 : ℝ) ^ L_low) ^ q * A ^ L_low) ^ 2 +
    (((2 : ℝ) ^ L_low) ^ q) ^ 2 * ((L_low : ℝ) + 1) ^ 2))
  have hK_up_pos : 1 ≤ K_up := by
    have hA_pow : 1 ≤ A ^ L_up := one_le_pow₀ hA
    have hsq_nn : 0 ≤ √(((L_up : ℝ) * (2 * ((2 : ℝ) ^ L_up) ^ q * A ^ L_up) ^ 2 +
        (((2 : ℝ) ^ L_up) ^ q) ^ 2 * ((L_up : ℝ) + 1) ^ 2)) := Real.sqrt_nonneg _
    unfold K_up; linarith
  have hK_low_pos : 1 ≤ K_low := by
    have hA_pow : 1 ≤ A ^ L_low := one_le_pow₀ hA
    have hsq_nn : 0 ≤ √(((L_low : ℝ) * (2 * ((2 : ℝ) ^ L_low) ^ q * A ^ L_low) ^ 2 +
        (((2 : ℝ) ^ L_low) ^ q) ^ 2 * ((L_low : ℝ) + 1) ^ 2)) := Real.sqrt_nonneg _
    unfold K_low; linarith
  let c_star := (1 / 2 : ℝ) / K_low
  have hc_star_pos : 0 < c_star := by unfold c_star; positivity
  have hc_le_C : c_star ≤ K_up := by
    have hc_le_half : c_star ≤ 1 / 2 := div_le_self (by norm_num) hK_low_pos
    linarith
  refine ⟨c_star, K_up, hc_star_pos, hc_le_C, fun M => ⟨?_, ?_⟩⟩
  · intro μ ν _ _ hμ hν hS
    obtain ⟨γ, hγ, hl, hr, hbound⟩ := (hgen M).1 μ ν hμ hν hS
    refine ⟨γ, hγ, hl, hr, fun Φ hΦ hΦ0 hdbl => ?_⟩
    obtain ⟨hint, hle⟩ := hbound Φ hΦ hΦ0
    refine ⟨hint, hle.trans ?_⟩
    exact costModulus_scale_le M d ha hb hp zero_lt_one h1_leC₀ hL_up hA hΦ hΦ0 hdbl
  · intro Φ hΦ hΦ0 hdbl
    obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, hlow⟩ := (hgen M).2 Φ hΦ hΦ0
    refine ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, fun η hη hl hr => ?_⟩
    obtain ⟨hint, hge⟩ := hlow η hη hl hr
    refine ⟨hint, ?_⟩
    have hscale := costModulus_scale_le M d ha hb hp hc₀_pos hc₀_le1 hL_low hA hΦ hΦ0 hdbl
    have hdiv : c_star * costModulus M d ha 1 Φ ≤ (1 / 2 : ℝ) * costModulus M d ha c₀ Φ := by
      unfold c_star
      rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans_le hK_low_pos)]
      have hmul := mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    exact hdiv.trans hge

/-! ### All-`p` compact Fourier–Wasserstein phase transition (`0 < p < ∞`) -/

/-- Power Fourier discrepancy budget `M(x) = D * x^h` with amplitude `D > 0` and order `h > 0`. -/
def Budget.scaledPower {h D : ℝ} (hh : 0 < h) (hD : 0 < D) : Budget h h where
  value x := D * x ^ h
  zero := by simp [Real.zero_rpow hh.ne']
  pos hx := mul_pos hD (Real.rpow_pos_of_pos hx h)
  lower _ _ := by ring_nf; exact le_rfl
  upper _ _ := by ring_nf; exact le_rfl

lemma Budget.scaledPower_weight {h D : ℝ} (hh : 0 < h) (hD : 0 < D) (d : ℕ)
    {r : ℝ} (hr : 0 < r) :
    (Budget.scaledPower hh hD).weight d r = r ^ (h + loss d) / D := by
  change r ^ loss d / (D * (r⁻¹) ^ h) = _
  rw [Real.inv_rpow hr.le, Real.rpow_add hr]
  have hD_ne : D ≠ 0 := hD.ne'
  have hr_ne : r ^ h ≠ 0 := (Real.rpow_pos_of_pos hr h).ne'
  field_simp

/-- Monotone extension of `r ↦ r^p` (`p > 0`) setting values `≤ 0` to `0`. -/
def powerCost (p r : ℝ) : ℝ := if 0 < r then r ^ p else 0

lemma powerCost_zero (p : ℝ) : powerCost p 0 = 0 := by simp [powerCost]

lemma powerCost_of_nonneg {p : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r) :
    powerCost p r = r ^ p := by
  unfold powerCost
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [Real.zero_rpow hp.ne']
  · simp [hpos]

lemma powerCost_mono {p : ℝ} (hp : 0 < p) : Monotone (powerCost p) := by
  intro x y hxy
  unfold powerCost
  split_ifs with hx hy hy
  · exact Real.rpow_le_rpow hx.le hxy hp.le
  · exfalso; exact hy (hx.trans_le hxy)
  · exact (Real.rpow_pos_of_pos hy p).le
  · exact le_rfl

lemma powerCost_doubling {p : ℝ} (hp : 0 < p) :
    1 ≤ (2 : ℝ) ^ p ∧ ∀ r > 0, powerCost p (2 * r) ≤ (2 : ℝ) ^ p * powerCost p r := by
  refine ⟨Real.one_le_rpow (by norm_num) hp.le, fun r hr => ?_⟩
  have h2r : 0 < 2 * r := by positivity
  simp only [powerCost, hr, h2r, ↓reduceIte]
  rw [Real.mul_rpow (by norm_num) hr.le]

lemma dyadic_criticalIndex_scaledPower_bounds {h D : ℝ} (hh : 0 < h) (hD : 0 < D)
    (hD1 : D ≤ 1) (d : ℕ) [NeZero d] :
    let M := Budget.scaledPower hh hD
    let k := criticalIndex M d hh
    let pc := h + loss d
    (1 / 2 : ℝ) * D ^ (1 / pc) ≤ dyadic k ∧ dyadic k ≤ D ^ (1 / pc) := by
  intro M k pc
  have hpc : 0 < pc := add_pos hh (loss_pos d)
  have hwk := weight_criticalIndex_le_one M d hh
  rw [Budget.scaledPower_weight hh hD d (dyadic_pos k), div_le_one hD] at hwk
  have h_up : dyadic k ≤ D ^ (1 / pc) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (dyadic_pos k).le _) hwk (one_div_nonneg.mpr hpc.le)
    rwa [← Real.rpow_mul (dyadic_pos k).le, mul_one_div_cancel hpc.ne', Real.rpow_one] at h1
  refine ⟨?_, h_up⟩
  by_cases hk0 : k = 0
  · rw [hk0, dyadic_zero]
    have hD_pow : D ^ (1 / pc) ≤ 1 :=
      Real.rpow_le_one hD.le hD1 (one_div_nonneg.mpr hpc.le)
    linarith
  · have hk1 : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one
    have hw_prev := one_lt_weight_of_lt_criticalIndex (M := M) (d := d) (ha := hh) hk1
    rw [Budget.scaledPower_weight hh hD d (dyadic_pos (k - 1)), one_lt_div hD] at hw_prev
    have hstep : dyadic (k - 1) = 2 * dyadic k := by
      have hk_eq : k = (k - 1) + 1 := by omega
      nth_rw 2 [hk_eq]
      rw [two_mul_dyadic_succ]
    rw [hstep] at hw_prev
    have h1 := Real.rpow_le_rpow hD.le hw_prev.le (one_div_nonneg.mpr hpc.le)
    rw [← Real.rpow_mul (mul_nonneg zero_le_two (dyadic_pos k).le),
      mul_one_div_cancel hpc.ne', Real.rpow_one] at h1
    linarith

lemma sum_rpow_geometric_le {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∑ i ∈ range n, (((2 : ℝ)⁻¹) ^ α) ^ i ≤ 1 / (1 - ((2 : ℝ)⁻¹) ^ α) := by
  set r := ((2 : ℝ)⁻¹) ^ α
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) α
  have hr_lt : r < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hα
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  rw [le_div_iff₀ h1r]
  have h_id : ∀ m : ℕ, (∑ i ∈ range m, r ^ i) * (1 - r) + r ^ m = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ]; linear_combination ih
  have hr_m : 0 ≤ r ^ n := pow_nonneg hr_pos.le n
  linarith [h_id n]

/-- **Sharp Supercritical Compact Fourier–Wasserstein Theorem (`h + d / 2 < p < ∞`)**:
Without any Lebesgue density lower bound `μ ≥ c Vol` (contrasting with Borda–Cuenin 2025), for
every `d ≥ 1`, `h > 0` (`1 < h + d / 2`), and supercritical exponent `p > h + d / 2`, the
worst-case `p`-th transport cost `inf_γ ∫ ‖x - y‖^p dγ` on the closed unit ball under Fourier
discrepancy `D` (`0 < D ≤ 1`) has exact linear order `Θ(D)` (so `W_p ≍ D^(1 / p)`), realized both
under the angular RMS bound `Angular μ ν h D` (upper) and pointwise `Uniform μ ν h D` (lower). -/
theorem supercritical_power_sharp (d : ℕ) [NeZero d] {h p : ℝ} (hh : 0 < h)
    (hpc : 1 < h + loss d) (hp : h + loss d < p) :
    ∃ c_p C_p : ℝ, 0 < c_p ∧ c_p ≤ C_p ∧ ∀ {D : ℝ}, 0 < D → D ≤ 1 →
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → FourierTransport.Angular μ ν h D →
        ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
          γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2 ^ p) γ ∧
          (∫ z, dist z.1 z.2 ^ p ∂γ) ≤ C_p * D) ∧
      (∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ FourierTransport.Uniform μ ν h D ∧
        ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
          η.fst = μ → η.snd = ν →
          Integrable (fun z => dist z.1 z.2 ^ p) η ∧
          c_p * D ≤ ∫ z, dist z.1 z.2 ^ p ∂η) := by
  have hp_pos : 0 < p := (zero_lt_one.trans hpc).trans hp
  obtain ⟨h2p_ge1, h2p_dbl⟩ := powerCost_doubling hp_pos
  obtain ⟨c_star, C_star, hc_pos, hc_le_C, hmod⟩ :=
    doubling_cost_sharp_modulus d hh le_rfl hpc h2p_ge1
  let pc := h + loss d
  have hpc_pos : 0 < pc := zero_lt_one.trans hpc
  have hdiff : 0 < 2 * (p - pc) := by linarith
  let K_geom := 1 / (1 - ((2 : ℝ)⁻¹) ^ (2 * (p - pc)))
  have hK_geom_pos : 0 < K_geom := by
    unfold K_geom
    have hr_lt : ((2 : ℝ)⁻¹) ^ (2 * (p - pc)) < 1 :=
      Real.rpow_lt_one (by positivity) (by norm_num) hdiff
    exact one_div_pos.mpr (sub_pos.mpr hr_lt)
  let U_const := C_star * ((2 : ℝ) ^ p + ((2 : ℝ) ^ p - 1) * √K_geom)
  let L_const := c_star * min 1 ((2 : ℝ) ^ p - 1)
  have h2p_gt1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp_pos
  have hL_pos : 0 < L_const := mul_pos hc_pos (lt_min zero_lt_one (sub_pos.mpr h2p_gt1))
  have hL_le_U : L_const ≤ U_const := by
    have h1 : min 1 ((2 : ℝ) ^ p - 1) ≤ (2 : ℝ) ^ p + ((2 : ℝ) ^ p - 1) * √K_geom := by
      have hnn : 0 ≤ ((2 : ℝ) ^ p - 1) * √K_geom :=
        mul_nonneg (sub_nonneg.mpr h2p_gt1.le) (Real.sqrt_nonneg _)
      have hmin : min 1 ((2 : ℝ) ^ p - 1) ≤ 1 := min_le_left _ _
      linarith
    exact (mul_le_mul hc_le_C h1 (le_min zero_le_one (sub_nonneg.mpr h2p_gt1.le))
      (hc_pos.le.trans hc_le_C))
  refine ⟨L_const, U_const, hL_pos, hL_le_U, fun {D} hD hD1 => ?_⟩
  let M := Budget.scaledPower hh hD
  let k := criticalIndex M d hh
  obtain ⟨hdk_low, hdk_up⟩ := dyadic_criticalIndex_scaledPower_bounds hh hD hD1 d
  -- Evaluate two-sided bounds on `costModulus M d hh 1 (powerCost p)`
  have hMod_up : costModulus M d hh 1 (powerCost p) ≤
      ((2 : ℝ) ^ p + ((2 : ℝ) ^ p - 1) * √K_geom) * D := by
    unfold costModulus
    change powerCost p (2 * 1 * dyadic k) +
      √(∑ i ∈ range k, ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
        M.weight d (dyadic i)) ^ 2) ≤ _
    have ht1 : powerCost p (2 * 1 * dyadic k) ≤ (2 : ℝ) ^ p * D := by
      rw [mul_one, powerCost_of_nonneg hp_pos (by have := dyadic_pos k; positivity),
        Real.mul_rpow (by norm_num) (dyadic_pos k).le]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (dyadic k) ^ p ≤ (D ^ (1 / pc)) ^ p :=
          Real.rpow_le_rpow (dyadic_pos k).le hdk_up hp_pos.le
        _ = D ^ (p / pc) := by rw [← Real.rpow_mul hD.le, one_div_mul_eq_div]
        _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hD hD1
          ((one_lt_div hpc_pos).mpr hp).le
        _ = D := Real.rpow_one D
    have hsum_le : ∑ i ∈ range k,
        ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
          M.weight d (dyadic i)) ^ 2 ≤
        (((2 : ℝ) ^ p - 1) * D) ^ 2 * K_geom := by
      have hterm : ∀ i ∈ range k,
          ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
            M.weight d (dyadic i)) ^ 2 =
          (((2 : ℝ) ^ p - 1) * D) ^ 2 * (((2 : ℝ)⁻¹) ^ (2 * (p - pc))) ^ i := by
        intro i _
        rw [mul_one, one_mul,
          powerCost_of_nonneg hp_pos (by have := dyadic_pos i; positivity),
          powerCost_of_nonneg hp_pos (dyadic_pos i).le,
          Budget.scaledPower_weight hh hD d (dyadic_pos i),
          Real.mul_rpow (by norm_num) (dyadic_pos i).le]
        have hsub_p : (2 : ℝ) ^ p * (dyadic i) ^ p - (dyadic i) ^ p =
            ((2 : ℝ) ^ p - 1) * (dyadic i) ^ p := by ring
        rw [hsub_p, div_div_eq_mul_div]
        have hrew_div : ((2 : ℝ) ^ p - 1) * (dyadic i) ^ p * D / (dyadic i) ^ pc =
            ((2 : ℝ) ^ p - 1) * D * ((dyadic i) ^ p / (dyadic i) ^ pc) := by ring
        have hpow_div : (dyadic i) ^ p / (dyadic i) ^ pc = (dyadic i) ^ (p - pc) :=
          (Real.rpow_sub (dyadic_pos i) p pc).symm
        rw [hrew_div, hpow_div]
        have hdy_pow : ((dyadic i) ^ (p - pc)) ^ 2 = (((2 : ℝ)⁻¹) ^ (2 * (p - pc))) ^ i := by
          unfold dyadic
          rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) i, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          have hexp_eq : (i : ℝ) * (p - pc) * ((2 : ℕ) : ℝ) = (2 * (p - pc)) * (i : ℝ) := by
            push_cast; ring
          rw [hexp_eq, Real.rpow_mul (by positivity), Real.rpow_natCast]
        rw [mul_pow, hdy_pow]
      rw [sum_congr rfl hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rpow_geometric_le hdiff k) (sq_nonneg _)
    have hsqrt_le : √(∑ i ∈ range k,
        ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
          M.weight d (dyadic i)) ^ 2) ≤ ((2 : ℝ) ^ p - 1) * √K_geom * D := by
      refine (Real.sqrt_le_sqrt hsum_le).trans_eq ?_
      have hnn : 0 ≤ ((2 : ℝ) ^ p - 1) * D :=
        mul_nonneg (sub_nonneg.mpr h2p_gt1.le) hD.le
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
      ring
    rw [add_mul]
    exact add_le_add ht1 hsqrt_le
  have hMod_low : min 1 ((2 : ℝ) ^ p - 1) * D ≤ costModulus M d hh 1 (powerCost p) := by
    unfold costModulus
    change _ ≤ powerCost p (2 * 1 * dyadic k) +
      √(∑ i ∈ range k, ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
        M.weight d (dyadic i)) ^ 2)
    by_cases hk0 : k = 0
    · rw [hk0, dyadic_zero, mul_one, mul_one, powerCost_of_nonneg hp_pos (by norm_num)]
      have h1 : min 1 ((2 : ℝ) ^ p - 1) * D ≤ 1 * 1 :=
        mul_le_mul (min_le_left _ _) hD1 hD.le zero_le_one
      linarith [h2p_gt1, Real.sqrt_nonneg (∑ i ∈ range 0,
        ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
          M.weight d (dyadic i)) ^ 2)]
    · have h0_mem : 0 ∈ range k := Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)
      have hsingle : (((2 : ℝ) ^ p - 1) * D) ^ 2 ≤
          ∑ i ∈ range k, ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
            M.weight d (dyadic i)) ^ 2 := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun i => ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
            M.weight d (dyadic i)) ^ 2) (fun _ _ => sq_nonneg _) h0_mem)
        rw [dyadic_zero, mul_one, mul_one, mul_one,
          powerCost_of_nonneg hp_pos (by norm_num),
          powerCost_of_nonneg hp_pos (by norm_num),
          Budget.scaledPower_weight hh hD d (by norm_num : (0 : ℝ) < 1)]
        simp only [Real.one_rpow]
        have hD_ne : D ≠ 0 := hD.ne'
        apply le_of_eq
        field_simp
      have hsqrt_ge : ((2 : ℝ) ^ p - 1) * D ≤
          √(∑ i ∈ range k, ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
            M.weight d (dyadic i)) ^ 2) := by
        have hnn : 0 ≤ ((2 : ℝ) ^ p - 1) * D :=
          mul_nonneg (sub_nonneg.mpr h2p_gt1.le) hD.le
        simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsingle
      have hΦ_nn : 0 ≤ powerCost p (2 * 1 * dyadic k) := by
        rw [← powerCost_zero p]
        exact powerCost_mono hp_pos (by have := dyadic_pos k; positivity)
      have hmin_le : min 1 ((2 : ℝ) ^ p - 1) * D ≤ ((2 : ℝ) ^ p - 1) * D :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
      exact hmin_le.trans (le_add_of_nonneg_of_le hΦ_nn hsqrt_ge)
  refine ⟨?_, ?_⟩
  · intro μ ν _ _ hμ hν hAng
    have hSph : M.Spherical μ ν 1 := ⟨zero_le_one, fun ξ => by
      simpa only [M, Budget.scaledPower, one_mul] using hAng.bound ξ⟩
    obtain ⟨γ, hγ, hl, hr, hbound⟩ := (hmod M).1 μ ν hμ hν hSph
    obtain ⟨hint, hle⟩ := hbound (powerCost p) (powerCost_mono hp_pos) (powerCost_zero p) h2p_dbl
    have heq_fn : (fun z : Space d × Space d => dist z.1 z.2 ^ p) =
        (fun z => powerCost p (dist z.1 z.2)) := by
      funext z; exact (powerCost_of_nonneg hp_pos dist_nonneg).symm
    rw [heq_fn]
    refine ⟨γ, hγ, hl, hr, hint, hle.trans ?_⟩
    have := mul_le_mul_of_nonneg_left hMod_up (hc_pos.le.trans hc_le_C)
    unfold U_const
    linarith
  · obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, hlow⟩ :=
      (hmod M).2 (powerCost p) (powerCost_mono hp_pos) (powerCost_zero p) h2p_dbl
    have hUnif : FourierTransport.Uniform μ ν h D :=
      ⟨hD.le, fun ξ => by simpa only [M, Budget.scaledPower] using hpt ξ⟩
    refine ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hUnif, fun η hη hl hr => ?_⟩
    obtain ⟨hint, hge⟩ := hlow η hη hl hr
    have heq_fn : (fun z : Space d × Space d => dist z.1 z.2 ^ p) =
        (fun z => powerCost p (dist z.1 z.2)) := by
      funext z; exact (powerCost_of_nonneg hp_pos dist_nonneg).symm
    rw [heq_fn]
    refine ⟨hint, ?_⟩
    have := mul_le_mul_of_nonneg_left hMod_low hc_pos.le
    unfold L_const
    linarith

/-- **Sharp Subcritical & Concave Compact Fourier–Wasserstein Theorem (`0 < p < h + d / 2`)**:
For every `d ≥ 1`, `h > 0` (`1 < h + d / 2`), and exponent `0 < p < h + d / 2` (covering both
concave metrics `0 < p ≤ 1` and subcritical `1 < p < h + d / 2` without density lower bounds), the
worst-case `p`-th transport cost `inf_γ ∫ ‖x - y‖^p dγ` on the closed unit ball under Fourier
discrepancy `D` (`0 < D ≤ 1`) has exact order `Θ(D^(p / (h + d / 2)))`. -/
theorem subcritical_power_sharp (d : ℕ) [NeZero d] {h p : ℝ} (hh : 0 < h)
    (hpc : 1 < h + loss d) (hp0 : 0 < p) (hp : p < h + loss d) :
    ∃ c_p C_p : ℝ, 0 < c_p ∧ c_p ≤ C_p ∧ ∀ {D : ℝ}, 0 < D → D ≤ 1 →
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → FourierTransport.Angular μ ν h D →
        ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
          γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2 ^ p) γ ∧
          (∫ z, dist z.1 z.2 ^ p ∂γ) ≤ C_p * D ^ (p / (h + loss d))) ∧
      (∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ FourierTransport.Uniform μ ν h D ∧
        ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
          η.fst = μ → η.snd = ν →
          Integrable (fun z => dist z.1 z.2 ^ p) η ∧
          c_p * D ^ (p / (h + loss d)) ≤ ∫ z, dist z.1 z.2 ^ p ∂η) := by
  obtain ⟨h2p_ge1, h2p_dbl⟩ := powerCost_doubling hp0
  obtain ⟨c_star, C_star, hc_pos, hc_le_C, hmod⟩ :=
    doubling_cost_sharp_modulus d hh le_rfl hpc h2p_ge1
  let pc := h + loss d
  have hpc_pos : 0 < pc := zero_lt_one.trans hpc
  have hdiff : 0 < 2 * (pc - p) := by linarith
  let K_geom := 1 / (1 - ((2 : ℝ)⁻¹) ^ (2 * (pc - p)))
  have hK_geom_pos : 0 < K_geom := by
    unfold K_geom
    have hr_lt : ((2 : ℝ)⁻¹) ^ (2 * (pc - p)) < 1 :=
      Real.rpow_lt_one (by positivity) (by norm_num) hdiff
    exact one_div_pos.mpr (sub_pos.mpr hr_lt)
  have h2p_gt1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
  let U_const := C_star * ((2 : ℝ) ^ p + ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (pc - p) * √K_geom)
  have hL_le_U : c_star ≤ U_const := by
    have h1 : 1 ≤ (2 : ℝ) ^ p + ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (pc - p) * √K_geom := by
      have hnn : 0 ≤ ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (pc - p) * √K_geom := by
        have := sub_nonneg.mpr h2p_gt1.le
        positivity
      linarith
    calc
      c_star ≤ C_star * 1 := by linarith
      _ ≤ U_const := mul_le_mul_of_nonneg_left h1 (hc_pos.le.trans hc_le_C)
  refine ⟨c_star, U_const, hc_pos, hL_le_U, fun {D} hD hD1 => ?_⟩
  let M := Budget.scaledPower hh hD
  let k := criticalIndex M d hh
  obtain ⟨hdk_low, hdk_up⟩ := dyadic_criticalIndex_scaledPower_bounds hh hD hD1 d
  -- Lower bound on `costModulus` directly from the critical threshold term `(2 * dyadic k)^p`
  have hMod_low : D ^ (p / pc) ≤ costModulus M d hh 1 (powerCost p) := by
    unfold costModulus
    change _ ≤ powerCost p (2 * 1 * dyadic k) +
      √(∑ i ∈ range k, ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
        M.weight d (dyadic i)) ^ 2)
    have h2dk : D ^ (1 / pc) ≤ 2 * 1 * dyadic k := by linarith
    have ht1 : D ^ (p / pc) ≤ powerCost p (2 * 1 * dyadic k) := by
      rw [powerCost_of_nonneg hp0 (by have := dyadic_pos k; positivity)]
      calc
        D ^ (p / pc) = (D ^ (1 / pc)) ^ p := by
          rw [← Real.rpow_mul hD.le, one_div_mul_eq_div]
        _ ≤ (2 * 1 * dyadic k) ^ p :=
          Real.rpow_le_rpow (by positivity) h2dk hp0.le
    exact le_add_of_le_of_nonneg ht1 (Real.sqrt_nonneg _)
  -- Upper bound on `costModulus`
  have hMod_up : costModulus M d hh 1 (powerCost p) ≤
      ((2 : ℝ) ^ p + ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (pc - p) * √K_geom) * D ^ (p / pc) := by
    unfold costModulus
    change powerCost p (2 * 1 * dyadic k) +
      √(∑ i ∈ range k, ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
        M.weight d (dyadic i)) ^ 2) ≤ _
    have ht1 : powerCost p (2 * 1 * dyadic k) ≤ (2 : ℝ) ^ p * D ^ (p / pc) := by
      rw [mul_one, powerCost_of_nonneg hp0 (by have := dyadic_pos k; positivity),
        Real.mul_rpow (by norm_num) (dyadic_pos k).le]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (dyadic k) ^ p ≤ (D ^ (1 / pc)) ^ p :=
          Real.rpow_le_rpow (dyadic_pos k).le hdk_up hp0.le
        _ = D ^ (p / pc) := by rw [← Real.rpow_mul hD.le, one_div_mul_eq_div]
    have hD_div_dk : D / (dyadic k) ^ (pc - p) ≤ (2 : ℝ) ^ (pc - p) * D ^ (p / pc) := by
      have hdk_pos : 0 < dyadic k := dyadic_pos k
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hdk_pos _)]
      have h2dk : D ^ (1 / pc) ≤ 2 * dyadic k := by linarith
      have hpow1 : (D ^ (1 / pc)) ^ (pc - p) ≤ (2 * dyadic k) ^ (pc - p) :=
        Real.rpow_le_rpow (by positivity) h2dk (by linarith)
      rw [Real.mul_rpow (by norm_num) hdk_pos.le, ← Real.rpow_mul hD.le] at hpow1
      have hexp_add : p / pc + (1 / pc) * (pc - p) = 1 := by
        have := hpc_pos.ne'; field_simp; ring
      calc
        D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
        _ = D ^ (p / pc + (1 / pc) * (pc - p)) := by rw [hexp_add]
        _ = D ^ (p / pc) * D ^ ((1 / pc) * (pc - p)) := Real.rpow_add hD _ _
        _ ≤ D ^ (p / pc) * ((2 : ℝ) ^ (pc - p) * (dyadic k) ^ (pc - p)) :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = (2 : ℝ) ^ (pc - p) * D ^ (p / pc) * (dyadic k) ^ (pc - p) := by ring
    have hsum_le : ∑ i ∈ range k,
        ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
          M.weight d (dyadic i)) ^ 2 ≤
        (((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (pc - p) * D ^ (p / pc)) ^ 2 * K_geom := by
      have hterm : ∀ i ∈ range k,
          ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
            M.weight d (dyadic i)) ^ 2 ≤
          (((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (pc - p) * D ^ (p / pc)) ^ 2 *
            (((2 : ℝ)⁻¹) ^ (2 * (pc - p))) ^ (k - 1 - i) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [mul_one, one_mul,
          powerCost_of_nonneg hp0 (by have := dyadic_pos i; positivity),
          powerCost_of_nonneg hp0 (dyadic_pos i).le,
          Budget.scaledPower_weight hh hD d (dyadic_pos i),
          Real.mul_rpow (by norm_num) (dyadic_pos i).le]
        have hsub_p : (2 : ℝ) ^ p * (dyadic i) ^ p - (dyadic i) ^ p =
            ((2 : ℝ) ^ p - 1) * (dyadic i) ^ p := by ring
        rw [hsub_p, div_div_eq_mul_div]
        have hratio : ((2 : ℝ) ^ p - 1) * (dyadic i) ^ p * D / (dyadic i) ^ pc =
            ((2 : ℝ) ^ p - 1) * (D / (dyadic k) ^ (pc - p)) *
              ((dyadic (k - i)) ^ (pc - p)) := by
          have hdy_split : dyadic k = dyadic (k - i) * dyadic i :=
            (dyadic_sub_mul (Nat.le_of_lt hi)).symm
          rw [hdy_split, Real.mul_rpow (dyadic_pos _).le (dyadic_pos _).le]
          have h1 : (dyadic i) ^ pc = (dyadic i) ^ p * (dyadic i) ^ (pc - p) := by
            rw [← Real.rpow_add (dyadic_pos i)]; ring_nf
          rw [h1]
          have h2 : (dyadic (k - i)) ^ (pc - p) ≠ 0 :=
            (Real.rpow_pos_of_pos (dyadic_pos _) _).ne'
          have h3 : (dyadic i) ^ p ≠ 0 := (Real.rpow_pos_of_pos (dyadic_pos i) _).ne'
          have h4 : (dyadic i) ^ (pc - p) ≠ 0 := (Real.rpow_pos_of_pos (dyadic_pos i) _).ne'
          field_simp
        rw [hratio]
        have hki : k - 1 - i ≤ k - i := by omega
        have hdy_le : (dyadic (k - i)) ^ (pc - p) ≤ (dyadic (k - 1 - i)) ^ (pc - p) :=
          Real.rpow_le_rpow (dyadic_pos _).le (dyadic_anti hki) (by linarith)
        have hbase_le : ((2 : ℝ) ^ p - 1) * (D / (dyadic k) ^ (pc - p)) *
            ((dyadic (k - i)) ^ (pc - p)) ≤
            ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (pc - p) * D ^ (p / pc)) *
              ((dyadic (k - 1 - i)) ^ (pc - p)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hD_div_dk (sub_nonneg.mpr h2p_gt1.le))
            hdy_le (Real.rpow_nonneg (dyadic_pos _).le _) ?_
          have := sub_nonneg.mpr h2p_gt1.le
          positivity
        have hnn_lhs : 0 ≤ ((2 : ℝ) ^ p - 1) * (D / (dyadic k) ^ (pc - p)) *
            ((dyadic (k - i)) ^ (pc - p)) :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr h2p_gt1.le)
            (div_nonneg hD.le (Real.rpow_nonneg (dyadic_pos k).le _)))
            (Real.rpow_nonneg (dyadic_pos _).le _)
        have hsq := pow_le_pow_left₀ hnn_lhs hbase_le 2
        refine hsq.trans_eq ?_
        have hdy_sq : ((dyadic (k - 1 - i)) ^ (pc - p)) ^ 2 =
            (((2 : ℝ)⁻¹) ^ (2 * (pc - p))) ^ (k - 1 - i) := by
          unfold dyadic
          rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (k - 1 - i), ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          have hexp_eq : ((k - 1 - i : ℕ) : ℝ) * (pc - p) * ((2 : ℕ) : ℝ) =
              (2 * (pc - p)) * ((k - 1 - i : ℕ) : ℝ) := by push_cast; ring
          rw [hexp_eq, Real.rpow_mul (by positivity), Real.rpow_natCast]
        rw [mul_pow, hdy_sq]
        ring
      refine (sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hrev : ∑ i ∈ range k, (((2 : ℝ)⁻¹) ^ (2 * (pc - p))) ^ (k - 1 - i) =
          ∑ j ∈ range k, (((2 : ℝ)⁻¹) ^ (2 * (pc - p))) ^ j := by
        refine Finset.sum_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
        · intro j hj; rw [Finset.mem_range] at hj; refine ⟨k - 1 - j, ?_, by omega⟩
          rw [Finset.mem_range]; omega
        · intros; rfl
      rw [hrev]
      exact sum_rpow_geometric_le hdiff k
    have hsqrt_le : √(∑ i ∈ range k,
        ((powerCost p (2 * 1 * dyadic i) - powerCost p (1 * dyadic i)) /
          M.weight d (dyadic i)) ^ 2) ≤
        ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (pc - p) * √K_geom * D ^ (p / pc) := by
      refine (Real.sqrt_le_sqrt hsum_le).trans_eq ?_
      have hnn : 0 ≤ ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (pc - p) * D ^ (p / pc) := by
        have := sub_nonneg.mpr h2p_gt1.le
        positivity
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
      ring
    rw [add_mul]
    exact add_le_add ht1 hsqrt_le
  refine ⟨?_, ?_⟩
  · intro μ ν _ _ hμ hν hAng
    have hSph : M.Spherical μ ν 1 := ⟨zero_le_one, fun ξ => by
      simpa only [M, Budget.scaledPower, one_mul] using hAng.bound ξ⟩
    obtain ⟨γ, hγ, hl, hr, hbound⟩ := (hmod M).1 μ ν hμ hν hSph
    obtain ⟨hint, hle⟩ := hbound (powerCost p) (powerCost_mono hp0) (powerCost_zero p) h2p_dbl
    have heq_fn : (fun z : Space d × Space d => dist z.1 z.2 ^ p) =
        (fun z => powerCost p (dist z.1 z.2)) := by
      funext z; exact (powerCost_of_nonneg hp0 dist_nonneg).symm
    rw [heq_fn]
    refine ⟨γ, hγ, hl, hr, hint, hle.trans ?_⟩
    have := mul_le_mul_of_nonneg_left hMod_up (hc_pos.le.trans hc_le_C)
    unfold U_const
    linarith
  · obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, hlow⟩ :=
      (hmod M).2 (powerCost p) (powerCost_mono hp0) (powerCost_zero p) h2p_dbl
    have hUnif : FourierTransport.Uniform μ ν h D :=
      ⟨hD.le, fun ξ => by simpa only [M, Budget.scaledPower] using hpt ξ⟩
    refine ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hUnif, fun η hη hl hr => ?_⟩
    obtain ⟨hint, hge⟩ := hlow η hη hl hr
    have heq_fn : (fun z : Space d × Space d => dist z.1 z.2 ^ p) =
        (fun z => powerCost p (dist z.1 z.2)) := by
      funext z; exact (powerCost_of_nonneg hp0 dist_nonneg).symm
    rw [heq_fn]
    refine ⟨hint, ?_⟩
    have := mul_le_mul_of_nonneg_left hMod_low hc_pos.le
    linarith

end TruthMines.FourierTail
