module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Core.Probability.StatMech.ContinuousGas.InfiniteVolume

/-!
# Partition functions and correlation functions as functions of the activity

For a stable and regular interaction, the power series with the coefficients `clusterCoeff` converge
for `|z| ≤ 1 / (e C b ^ 2)`, in finite and in infinite volume.

* `norm_reducedCorrelation_le`, `differentiableOn_reducedCorrelation`: bounds and analyticity of the
  correlation functions in the activity.
* `tendstoUniformlyOn_reducedCorrelation`: the thermodynamic limit of the correlation functions.
* `tendsto_reducedCorrelation_append`: the factorization of the correlation functions for distant
  groups of particles.
* `fixedPartition_nil_eq_exp`: in a finite volume, the partition function is the exponential of the
  Mayer series, so it has no zeros in this disc (`fixedPartition_nil_ne_zero`).
* `fixedPartition_div`: in a finite volume, `reducedCorrelation` is the quotient of the partition
  function with fixed particles and the partition function.

References: O. Penrose, *Convergence of fugacity expansions for fluids and lattice gases*, J. Math.
Phys. 4 (1963) 1312–1320; D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. 25
(1963) 109–120; D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin, 1969, Chapter 4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.ContinuousGas

open Finset Filter Metric MeasureTheory Topology
open scoped Nat

/-- Power series converge uniformly on a closed disc if their coefficients converge and have a
common bound which is summable at the radius. -/
theorem tendstoUniformlyOn_tsum_pow {ι : Type*} {l : Filter ι} {a : ι → ℕ → ℝ} {a' u : ℕ → ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hu : Summable fun k ↦ u k * r ^ k)
    (hle : ∀ᶠ i in l, ∀ k, |a i k| ≤ u k) (ha : ∀ k, Tendsto (fun i ↦ a i k) l (𝓝 (a' k))) :
    TendstoUniformlyOn (fun i (z : ℂ) ↦ ∑' k, (a i k : ℂ) * z ^ k)
      (fun z ↦ ∑' k, (a' k : ℂ) * z ^ k) l (closedBall 0 r) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun s _ ↦ by simp
  have ha' (k : ℕ) : |a' k| ≤ u k := le_of_tendsto (ha k).abs (hle.mono fun i hi ↦ hi k)
  have hsum {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ u k) {z : ℂ} (hz : ‖z‖ ≤ r) :
      Summable fun k ↦ (c k : ℂ) * z ^ k := by
    refine Summable.of_norm_bounded hu fun k ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hc k) (pow_le_pow_left₀ (norm_nonneg z) hz k) (by positivity)
      ((abs_nonneg _).trans (hc k))
  have h₁ : ∀ᶠ i in l, ∀ k, |a i k - a' k| * r ^ k ≤ 2 * (u k * r ^ k) := by
    filter_upwards [hle] with i hi k
    calc |a i k - a' k| * r ^ k ≤ (|a i k| + |a' k|) * r ^ k :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
      _ ≤ (u k + u k) * r ^ k :=
          mul_le_mul_of_nonneg_right (add_le_add (hi k) (ha' k)) (by positivity)
      _ = 2 * (u k * r ^ k) := by ring
  have h₂ : Tendsto (fun i ↦ ∑' k, |a i k - a' k| * r ^ k) l (𝓝 0) := by
    have h₃ := tendsto_tsum_of_dominated_convergence (f := fun i k ↦ |a i k - a' k| * r ^ k)
      (g := fun _ ↦ (0 : ℝ)) (hu.mul_left 2) (fun k ↦ by
        simpa using (((ha k).sub_const (a' k)).abs.mul_const (r ^ k)))
      (h₁.mono fun i hi k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hi k)
    simpa using h₃
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hle, h₁, h₂.eventually_lt_const hε] with i hi hi₁ hi₂ z hz
  rw [mem_closedBall_zero_iff] at hz
  have h₄ : Summable fun k ↦ |a i k - a' k| * r ^ k :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) hi₁ (hu.mul_left 2)
  rw [dist_comm, dist_eq_norm, ← (hsum hi hz).tsum_sub (hsum ha' hz)]
  refine (tsum_of_norm_bounded h₄.hasSum fun k ↦ ?_).trans_lt hi₂
  rw [← sub_mul, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (abs_nonneg _)

theorem continuousOn_tsum_pow {a : ℕ → ℝ} {r : ℝ} (ha : Summable fun k ↦ |a k| * r ^ k) :
    ContinuousOn (fun z : ℂ ↦ ∑' k, (a k : ℂ) * z ^ k) (closedBall 0 r) := by
  refine continuousOn_tsum (fun k ↦ by fun_prop) ha fun k z hz ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz) k) (abs_nonneg _)

theorem hasDerivAt_tsum_pow {a d : ℕ → ℝ} (had : ∀ k : ℕ, ((k : ℝ) + 1) * a (k + 1) = d k) {r : ℝ}
    (hd : Summable fun k ↦ |d k| * r ^ k) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    HasDerivAt (fun z : ℂ ↦ ∑' k, (a k : ℂ) * z ^ k) (∑' k, (d k : ℂ) * z ^ k) z := by
  have hr : 0 < r := pos_of_mem_ball hz
  set d' : ℕ → ℂ → ℂ := fun k z ↦ (a k : ℂ) * (k * z ^ (k - 1)) with hd'
  have h₀ (z : ℂ) : d' 0 z = 0 := by simp [hd']
  have h₁ (k : ℕ) (z : ℂ) : d' (k + 1) z = (d k : ℂ) * z ^ k := by
    simp only [hd', ← had k, Nat.add_sub_cancel]
    push_cast
    ring
  set u : ℕ → ℝ := fun k ↦ Nat.casesOn k 0 fun k ↦ |d k| * r ^ k with hu
  have hus : Summable u := (summable_nat_add_iff 1).1 hd
  have h₂ : ∀ k, ∀ w ∈ ball (0 : ℂ) r, ‖d' k w‖ ≤ u k := by
    rintro (_ | k) w hw
    · exact (by rw [h₀, norm_zero] : ‖d' 0 w‖ ≤ 0)
    · rw [h₁, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw).le k) (abs_nonneg _)
  have h₃ := hasDerivAt_tsum_of_isPreconnected hus isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (g := fun k (z : ℂ) ↦ (a k : ℂ) * z ^ k) (g' := d')
    (fun k w _ ↦ (hasDerivAt_pow k w).const_mul _) h₂ (mem_ball_self hr)
    (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [Finset.notMem_singleton.1 hk]) hz
  convert h₃ using 1
  rw [(Summable.of_norm_bounded hus fun k ↦ h₂ k z hz).tsum_eq_zero_add, h₀, zero_add]
  exact tsum_congr fun k ↦ (h₁ k z).symm

variable {X : Type*} [MeasurableSpace X] {g : X → X → ℝ} {b C r : ℝ} {μ : Measure X}

/-- The power series in the activity with the coefficients `clusterCoeff`. In a finite volume it is
the quotient of the partition function with fixed particles at `L` and the partition function. -/
noncomputable def reducedCorrelation (g : X → X → ℝ) (μ : Measure X) (z : ℂ) (L : List X) : ℂ :=
  ∑' k, (clusterCoeff g μ k L : ℂ) * z ^ k

theorem reducedCorrelation_nil (g : X → X → ℝ) (μ : Measure X) (z : ℂ) :
    reducedCorrelation g μ z [] = 1 := by
  rw [reducedCorrelation, tsum_eq_single 0 fun k hk ↦ by simp [clusterCoeff_nil, hk]]
  simp [clusterCoeff_nil]

theorem abs_clusterCoeff_le' [SigmaFinite μ] (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (k : ℕ) (L : List X) : |clusterCoeff g μ k L| ≤
      (b ^ 2) ^ (L.length - 1) * (treeNumber L.length k * (C * b ^ 2) ^ k) := by
  refine (abs_clusterCoeff_le hg hμ k L).trans_eq ?_
  generalize L.length = n
  rcases n with _ | n
  · rcases k with _ | k
    · simp
    · simp [treeNumber_zero_succ]
  · rw [show n + 1 + k - 1 = n + k by omega, Nat.add_sub_cancel, pow_add, mul_pow]
    ring

theorem summable_bound [Nonempty X] (hμ : IsRegularFactor g μ C)
    (hr : 0 ≤ r) (hr' : Real.exp 1 * (C * b ^ 2 * r) ≤ 1) (n : ℕ) :
    Summable fun k ↦ (b ^ 2) ^ (n - 1) * (treeNumber n k * (C * b ^ 2) ^ k) * r ^ k := by
  have hC := hμ.nonneg
  convert (summable_treeNumber (by positivity) hr' n).mul_left ((b ^ 2) ^ (n - 1)) using 2 with k
  rw [mul_pow _ r]
  ring

/-- The correlation functions of the gas in infinite volume are bounded, with an explicit
constant. -/
theorem norm_reducedCorrelation_le [SigmaFinite μ] (hg : IsStableFactor g b)
    (hμ : IsRegularFactor g μ C) {z : ℂ} (hz : Real.exp 1 * (C * b ^ 2 * ‖z‖) ≤ 1) (L : List X) :
    ‖reducedCorrelation g μ z L‖ ≤ (b ^ 2) ^ (L.length - 1) * Real.exp 1 ^ L.length := by
  rcases L with _ | ⟨x, L₀⟩
  · simp [reducedCorrelation_nil]
  have : Nonempty X := ⟨x⟩
  generalize x :: L₀ = L
  have hC := hμ.nonneg
  have h₁ := (summable_treeNumber (by positivity) hz L.length).hasSum.mul_left
    ((b ^ 2) ^ (L.length - 1))
  refine (tsum_of_norm_bounded h₁ fun k ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (tsum_treeNumber_le (by positivity) hz _) (by positivity))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow _ ‖z‖]
  calc |clusterCoeff g μ k L| * ‖z‖ ^ k
      ≤ (b ^ 2) ^ (L.length - 1) * (treeNumber L.length k * (C * b ^ 2) ^ k) * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right (abs_clusterCoeff_le' hg hμ k L) (by positivity)
    _ = _ := by ring

theorem summable_norm_clusterCoeff [SigmaFinite μ] (hg : IsStableFactor g b)
    (hμ : IsRegularFactor g μ C) {z : ℂ} (hz : Real.exp 1 * (C * b ^ 2 * ‖z‖) ≤ 1) (L : List X) :
    Summable fun k ↦ ‖(clusterCoeff g μ k L : ℂ) * z ^ k‖ := by
  rcases L with _ | ⟨x, L₀⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [clusterCoeff_nil, Finset.notMem_singleton.1 hk]
  have : Nonempty X := ⟨x⟩
  generalize x :: L₀ = L
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_bound hμ (norm_nonneg z) hz L.length)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_clusterCoeff_le' hg hμ k L) (by positivity)

/-- The reduced correlation functions are analytic in the activity. -/
theorem differentiableOn_reducedCorrelation [SigmaFinite μ] (hg : IsStableFactor g b)
    (hμ : IsRegularFactor g μ C) (hr : Real.exp 1 * (C * b ^ 2 * r) ≤ 1) (L : List X) :
    DifferentiableOn ℂ (fun z ↦ reducedCorrelation g μ z L) (ball 0 r) := by
  rcases le_or_gt r 0 with hr₀ | hr₀
  · rw [ball_eq_empty.2 hr₀]
    exact differentiableOn_empty
  have hz : Real.exp 1 * (C * b ^ 2 * ‖(r : ℂ)‖) ≤ 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_norm_clusterCoeff hg hμ hz L)
    (fun k ↦ (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (clusterCoeff g μ k L : ℂ) * z ^ k
      ).differentiableOn) isOpen_ball fun k w hw ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real r, Real.norm_eq_abs r,
    abs_of_pos hr₀]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw).le k) (norm_nonneg _)

/-- **Thermodynamic limit of the correlation functions**, uniformly in the activity. -/
theorem tendstoUniformlyOn_reducedCorrelation [SigmaFinite μ] (hg : IsStableFactor g b)
    (hμ : IsRegularFactor g μ C) (hr₀ : 0 ≤ r) (hr : Real.exp 1 * (C * b ^ 2 * r) ≤ 1)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Λ : ι → Set X}
    (hΛm : ∀ᶠ i in l, MeasurableSet (Λ i)) (hΛ : ∀ x, ∀ᶠ i in l, x ∈ Λ i) (L : List X) :
    TendstoUniformlyOn (fun i z ↦ reducedCorrelation g (μ.restrict (Λ i)) z L)
      (fun z ↦ reducedCorrelation g μ z L) l (closedBall 0 r) := by
  rcases L with _ | ⟨x, L₀⟩
  · simp only [reducedCorrelation_nil]
    exact fun s hs ↦ Eventually.of_forall fun i z _ ↦ refl_mem_uniformity hs
  have : Nonempty X := ⟨x⟩
  generalize x :: L₀ = L
  exact tendstoUniformlyOn_tsum_pow hr₀ (summable_bound hμ hr₀ hr L.length)
    (Eventually.of_forall fun i k ↦ abs_clusterCoeff_le' hg (hμ.restrict (Λ i)) k L)
    fun k ↦ tendsto_clusterCoeff hg hμ hΛm hΛ k L

/-- The truncated correlations tend to zero at infinity: the correlation functions factorize when a
part of the points moves away from every point. -/
theorem tendsto_reducedCorrelation_append [SigmaFinite μ] (hg : IsStableFactor g b)
    (hμ : IsRegularFactor g μ C) {z : ℂ} (hz : Real.exp 1 * (C * b ^ 2 * ‖z‖) ≤ 1)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → List X} {L' : List X}
    (hn : ∀ i, (M i).length = L'.length)
    (hM : ∀ x, Tendsto (fun i ↦ ((M i).map (g x)).prod) l (𝓝 1))
    (hc : ∀ i k, clusterCoeff g μ k (M i) = clusterCoeff g μ k L') (L : List X) :
    Tendsto (fun i ↦ reducedCorrelation g μ z (L ++ M i)) l
      (𝓝 (reducedCorrelation g μ z L * reducedCorrelation g μ z L')) := by
  have h₁ : reducedCorrelation g μ z L * reducedCorrelation g μ z L' =
      ∑' k, ((∑ p ∈ antidiagonal k, clusterCoeff g μ p.1 L * clusterCoeff g μ p.2 L' : ℝ) : ℂ) *
        z ^ k := by
    rw [reducedCorrelation, reducedCorrelation,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (summable_norm_clusterCoeff hg hμ hz L) (summable_norm_clusterCoeff hg hμ hz L')]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    push_cast
    ring
  rw [h₁]
  rcases isEmpty_or_nonempty X with hX | hX
  · have hnil (A : List X) : A = [] := by
      rcases A with _ | ⟨x, -⟩
      · rfl
      · exact isEmptyElim x
    have h₂ (i : ι) : L ++ M i = L := by rw [hnil (M i), List.append_nil]
    simp only [h₂]
    rw [← h₁, hnil L', reducedCorrelation_nil, mul_one]
    exact tendsto_const_nhds
  exact (tendstoUniformlyOn_tsum_pow (norm_nonneg z)
    (summable_bound hμ (norm_nonneg z) hz (L.length + L'.length))
    (Eventually.of_forall fun i k ↦ by
      simpa only [List.length_append, hn i] using abs_clusterCoeff_le' hg hμ k (L ++ M i))
    fun k ↦ tendsto_clusterCoeff_append hg hμ hn hM
      (fun k ↦ by simpa only [hc] using tendsto_const_nhds) k L).tendsto_at
        (mem_closedBall_zero_iff.2 le_rfl)

section FiniteVolume

variable [IsFiniteMeasure μ]

/-- The partition function of the gas in a finite volume, with particles fixed at the entries of
`L`. For `L = []` this is the grand canonical partition function. -/
noncomputable def fixedPartition (g : X → X → ℝ) (μ : Measure X) (z : ℂ) (L : List X) : ℂ :=
  ∑' k, (volumeCoeff g μ k L : ℂ) * z ^ k

theorem abs_volumeCoeff_le (hg : IsStableFactor g b) (k : ℕ) (L : List X) :
    |volumeCoeff g μ k L| ≤ b ^ L.length * ((b * μ.real Set.univ) ^ k / k !) := by
  have h₁ : |∫ w : Fin k → X, pairWeight g (L ++ List.ofFn w) ∂Measure.pi fun _ ↦ μ| ≤
      b ^ (L.length + k) * μ.real Set.univ ^ k := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin k ↦ μ)
      (C := b ^ (L.length + k))
      (Eventually.of_forall fun w ↦ ?_)).trans_eq ?_
    · simpa using hg.abs_weight_le (L ++ List.ofFn w)
    · simp [measureReal_def, Measure.pi_univ]
  rw [volumeCoeff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k ! : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  rw [pow_add, mul_pow]
  ring

theorem summable_norm_volumeCoeff (hg : IsStableFactor g b) (z : ℂ) (L : List X) :
    Summable fun k ↦ ‖(volumeCoeff g μ k L : ℂ) * z ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((Real.summable_pow_div_factorial (b * μ.real Set.univ * ‖z‖)).mul_left (b ^ L.length))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (abs_volumeCoeff_le hg k L) (by positivity)).trans_eq ?_
  rw [mul_pow _ ‖z‖]
  ring

theorem fixedPartition_eq_mul (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C) {z : ℂ}
    (hz : Real.exp 1 * (C * b ^ 2 * ‖z‖) ≤ 1) (L : List X) :
    fixedPartition g μ z L = reducedCorrelation g μ z L * fixedPartition g μ z [] := by
  rw [reducedCorrelation, fixedPartition, fixedPartition,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_clusterCoeff hg hμ hz L) (summable_norm_volumeCoeff hg z [])]
  refine tsum_congr fun k ↦ ?_
  rw [volumeCoeff_eq_sum hg hμ, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
  push_cast
  ring

theorem succ_mul_volumeCoeff_nil (hg : IsStableFactor g b) (k : ℕ) :
    ((k : ℝ) + 1) * volumeCoeff g μ (k + 1) [] = ∫ x, volumeCoeff g μ k [x] ∂μ := by
  have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).symm
  have h₂ : Integrable (fun p : X × (Fin k → X) ↦ pairWeight g (p.1 :: List.ofFn p.2))
      (μ.prod (Measure.pi fun _ ↦ μ)) := by
    refine Integrable.of_bound (C := b ^ (k + 1)) ?_ (Eventually.of_forall fun p ↦ ?_)
    · have h₃ := (measurableOnTuples_pairWeight hg.measurable (k + 1)).comp h₁.measurable
      refine h₃.aestronglyMeasurable.congr (Eventually.of_forall fun p ↦ ?_)
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, List.ofFn_succ]
    · simpa using hg.abs_weight_le (p.1 :: List.ofFn p.2)
  simp only [volumeCoeff, List.nil_append, List.cons_append]
  rw [integral_const_mul, ← integral_prod _ h₂, ← h₁.integral_comp', ← mul_assoc]
  congr 1
  · rw [Nat.factorial_succ]
    push_cast
    field_simp
  · refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, List.ofFn_succ]

/-- The coefficients of the logarithm of the partition function in a finite volume. -/
noncomputable def logCoeff (g : X → X → ℝ) (μ : Measure X) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (∫ x, clusterCoeff g μ k [x] ∂μ) / (k + 1)

/-- The logarithm of the partition function in a finite volume, as a power series in the
activity. -/
noncomputable def logPartition (g : X → X → ℝ) (μ : Measure X) (z : ℂ) : ℂ :=
  ∑' k, (logCoeff g μ k : ℂ) * z ^ k

theorem logCoeff_succ (g : X → X → ℝ) (μ : Measure X) (k : ℕ) :
    ((k : ℝ) + 1) * logCoeff g μ (k + 1) = ∫ x, clusterCoeff g μ k [x] ∂μ := by
  rw [logCoeff]
  field_simp

theorem abs_integral_clusterCoeff_le (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (k : ℕ) : |∫ x, clusterCoeff g μ k [x] ∂μ| ≤
      treeNumber 1 k * (C * b ^ 2) ^ k * μ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ ?_)
  simpa using abs_clusterCoeff_le' hg hμ k [x]

theorem integrable_clusterCoeff_singleton (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (k : ℕ) : Integrable (fun x ↦ clusterCoeff g μ k [x]) μ := by
  have h₁ : Measurable fun x ↦ clusterCoeff g μ k [x] := by
    simpa [Function.comp_def] using (measurableOnTuples_clusterCoeff hg.measurable μ k 1).comp
      (measurable_pi_iff.2 fun _ ↦ measurable_id : Measurable fun (x : X) (_ : Fin 1) ↦ x)
  exact Integrable.of_bound h₁.aestronglyMeasurable (treeNumber 1 k * (C * b ^ 2) ^ k)
    (Eventually.of_forall fun x ↦ by simpa using abs_clusterCoeff_le' hg hμ k [x])

/-- The coefficients of the equation `Ξ' = (log Ξ)' Ξ` for the partition function `Ξ` in a finite
volume. -/
theorem succ_mul_volumeCoeff_nil_eq_sum (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (k : ℕ) : ((k : ℝ) + 1) * volumeCoeff g μ (k + 1) [] =
      ∑ p ∈ antidiagonal k, (∫ x, clusterCoeff g μ p.1 [x] ∂μ) * volumeCoeff g μ p.2 [] := by
  rw [succ_mul_volumeCoeff_nil hg]
  simp only [volumeCoeff_eq_sum hg hμ k [_]]
  rw [integral_finsetSum _ fun p _ ↦ (integrable_clusterCoeff_singleton hg hμ p.1).mul_const _]
  exact sum_congr rfl fun p _ ↦ integral_mul_const _ _

variable [Nonempty X]

theorem summable_abs_integral_clusterCoeff (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (hr : 0 ≤ r) (hr' : Real.exp 1 * (C * b ^ 2 * r) ≤ 1) :
    Summable fun k ↦ |∫ x, clusterCoeff g μ k [x] ∂μ| * r ^ k := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((summable_bound hμ hr hr' 1).mul_left (μ.real Set.univ))
  refine (mul_le_mul_of_nonneg_right (abs_integral_clusterCoeff_le hg hμ k)
    (by positivity)).trans_eq ?_
  simp
  ring

theorem summable_abs_logCoeff (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (hr : 0 ≤ r) (hr' : Real.exp 1 * (C * b ^ 2 * r) ≤ 1) :
    Summable fun k ↦ |logCoeff g μ k| * r ^ k := by
  refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((summable_abs_integral_clusterCoeff hg hμ hr hr').mul_left r))
  have h₁ : |logCoeff g μ (k + 1)| ≤ |∫ x, clusterCoeff g μ k [x] ∂μ| := by
    rw [← logCoeff_succ, abs_mul]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc |logCoeff g μ (k + 1)| * r ^ (k + 1)
      ≤ |∫ x, clusterCoeff g μ k [x] ∂μ| * r ^ (k + 1) :=
        mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = r * (|∫ x, clusterCoeff g μ k [x] ∂μ| * r ^ k) := by ring

/-- **The Mayer series.** In a finite volume the partition function is the exponential of the power
series with the coefficients `logCoeff`. -/
theorem fixedPartition_nil_eq_exp (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C) {z : ℂ}
    (hz : Real.exp 1 * (C * b ^ 2 * ‖z‖) ≤ 1) :
    fixedPartition g μ z [] = Complex.exp (logPartition g μ z) := by
  have hzero : fixedPartition g μ 0 [] = Complex.exp (logPartition g μ 0) := by
    rw [fixedPartition, logPartition, tsum_eq_single 0 fun k hk ↦ by simp [hk],
      tsum_eq_single 0 fun k hk ↦ by simp [hk]]
    simp [logCoeff, volumeCoeff_zero, pairWeight]
  rcases eq_or_ne z 0 with rfl | hz₀
  · exact hzero
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz₀
  have hvol : Summable fun k ↦ |volumeCoeff g μ k []| * ‖z‖ ^ k := by
    simpa [norm_mul, norm_pow] using summable_norm_volumeCoeff hg z []
  have hint := summable_abs_integral_clusterCoeff hg hμ hr.le hz
  -- the coefficients of the derivative of the partition function
  set d : ℕ → ℝ := fun k ↦ ∑ p ∈ antidiagonal k,
    (∫ x, clusterCoeff g μ p.1 [x] ∂μ) * volumeCoeff g μ p.2 [] with hd
  have hmul (k : ℕ) (w : ℂ) : (d k : ℂ) * w ^ k = ∑ p ∈ antidiagonal k,
      ((∫ x, clusterCoeff g μ p.1 [x] ∂μ : ℝ) : ℂ) * w ^ p.1 *
        ((volumeCoeff g μ p.2 [] : ℂ) * w ^ p.2) := by
    rw [hd, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    push_cast
    ring
  have hn {a : ℕ → ℝ} (ha : Summable fun k ↦ |a k| * ‖z‖ ^ k) {w : ℂ} (hw : ‖w‖ ≤ ‖z‖) :
      Summable fun k ↦ ‖(a k : ℂ) * w ^ k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ha
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw k) (abs_nonneg _)
  have hds : Summable fun k ↦ |d k| * ‖z‖ ^ k := by
    have h₁ := (summable_norm_sum_mul_antidiagonal_of_summable_norm (hn hint le_rfl)
      (hn hvol le_rfl))
    refine h₁.congr fun k ↦ ?_
    rw [← hmul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hderiv : ∀ w ∈ ball (0 : ℂ) ‖z‖,
      HasDerivAt (fun w ↦ fixedPartition g μ w [] * Complex.exp (-logPartition g μ w)) 0 w := by
    intro w hw
    have hw' : ‖w‖ ≤ ‖z‖ := (mem_ball_zero_iff.1 hw).le
    have h₁ : HasDerivAt (fun w ↦ fixedPartition g μ w [])
        ((∑' k, ((∫ x, clusterCoeff g μ k [x] ∂μ : ℝ) : ℂ) * w ^ k) * fixedPartition g μ w [])
        w := by
      refine (hasDerivAt_tsum_pow (a := fun k ↦ volumeCoeff g μ k [])
        (succ_mul_volumeCoeff_nil_eq_sum hg hμ) hds hw).congr_deriv ?_
      rw [fixedPartition, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (hn hint hw') (hn hvol hw')]
      exact tsum_congr fun k ↦ hmul k w
    have h₂ : HasDerivAt (fun w ↦ logPartition g μ w)
        (∑' k, ((∫ x, clusterCoeff g μ k [x] ∂μ : ℝ) : ℂ) * w ^ k) w :=
      hasDerivAt_tsum_pow (logCoeff_succ g μ) hint hw
    refine (h₁.fun_mul h₂.fun_neg.cexp).congr_deriv ?_
    ring
  have hball : Set.EqOn (fun w ↦ fixedPartition g μ w [])
      (fun w ↦ Complex.exp (logPartition g μ w)) (ball 0 ‖z‖) := by
    intro w hw
    have h₁ := (convex_ball (0 : ℂ) ‖z‖).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun w ↦ fixedPartition g μ w [] * Complex.exp (-logPartition g μ w))
      (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        ext
        simpa using (hderiv w hw).deriv) hw (mem_ball_self hr)
    dsimp only at h₁ ⊢
    rw [hzero, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Complex.exp_neg,
      mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at h₁
    exact h₁
  exact hball.of_subset_closure (continuousOn_tsum_pow hvol)
    (continuousOn_tsum_pow (summable_abs_logCoeff hg hμ hr.le hz)).cexp ball_subset_closedBall
    (closure_ball (0 : ℂ) hr.ne').superset (mem_closedBall_zero_iff.2 le_rfl)

/-- The partition function has no zeros in the disc of the Mayer series, in any finite volume. -/
theorem fixedPartition_nil_ne_zero (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C) {z : ℂ}
    (hz : Real.exp 1 * (C * b ^ 2 * ‖z‖) ≤ 1) : fixedPartition g μ z [] ≠ 0 := by
  rw [fixedPartition_nil_eq_exp hg hμ hz]
  exact Complex.exp_ne_zero _

/-- In a finite volume the reduced correlation functions are quotients of partition functions. -/
theorem fixedPartition_div (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C) {z : ℂ}
    (hz : Real.exp 1 * (C * b ^ 2 * ‖z‖) ≤ 1) (L : List X) :
    fixedPartition g μ z L / fixedPartition g μ z [] = reducedCorrelation g μ z L := by
  rw [fixedPartition_eq_mul hg hμ hz, mul_div_cancel_right₀ _ (fixedPartition_nil_ne_zero hg hμ hz)]

end FiniteVolume

end TruthMines.Core.Probability.StatMech.ContinuousGas
