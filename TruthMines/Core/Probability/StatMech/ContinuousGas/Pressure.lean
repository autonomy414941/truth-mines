module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TruthMines.Core.Probability.StatMech.ContinuousGas.Activity

/-!
# The pressure of a classical gas at small activity

Consider an interaction in a normed space which is stable, regular, and invariant under
translations.

* `IsVanHove`: families of volumes whose boundaries become small compared with their volumes. The
  balls about the origin are an example (`isVanHove_closedBall`).
* `tendstoUniformlyOn_logPartition_div`: along such a family, the logarithm of the partition
  function divided by the volume converges to the `pressure`, uniformly in a disc of complex
  activities.
* `abs_pressureCoeff_le`: Penrose's bound for the coefficients of the pressure.
* `hasDerivAt_pressure`: the derivative of the pressure is the reduced correlation function of one
  particle.

The coefficients of the logarithm of the partition function are integrals over `Λ` of the
coefficients for one particle in `Λ`. For particles far from the boundary these are close to the
coefficients in infinite volume, which do not depend on the particle.

References: O. Penrose, *Convergence of fugacity expansions for fluids and lattice gases*, J. Math.
Phys. 4 (1963) 1312–1320; D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. 25
(1963) 109–120; D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin, 1969, Chapter 4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.ContinuousGas

open Filter Metric MeasureTheory Topology
open scoped Nat

/-- Sets `Λ i` of finite positive volume whose boundaries become small compared with their volumes:
for every `R`, the part of the volume of `Λ i` which is taken by the points whose ball of radius `R`
is not contained in `Λ i` tends to zero. -/
structure IsVanHove {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (μ : Measure E)
    {ι : Type*} (l : Filter ι) (Λ : ι → Set E) : Prop where
  measurableSet : ∀ᶠ i in l, MeasurableSet (Λ i)
  measure_ne_zero : ∀ᶠ i in l, μ (Λ i) ≠ 0
  measure_ne_top : ∀ᶠ i in l, μ (Λ i) ≠ ⊤
  tendsto_boundary : ∀ R : ℝ, Tendsto
    (fun i ↦ μ.real {x ∈ Λ i | ¬ closedBall x R ⊆ Λ i} / μ.real (Λ i)) l (𝓝 0)

section Example

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Balls whose radii tend to infinity form a van Hove family. For the maximum norm on `ℝ^d` these
are the cubes `[-t, t]^d`. -/
theorem isVanHove_closedBall : IsVanHove μ atTop fun t : ℝ ↦ closedBall (0 : E) t where
  measurableSet := Eventually.of_forall fun _ ↦ measurableSet_closedBall
  measure_ne_zero := (eventually_gt_atTop 0).mono fun _ ht ↦ (measure_closedBall_pos μ 0 ht).ne'
  measure_ne_top := Eventually.of_forall fun _ ↦ measure_closedBall_lt_top.ne
  tendsto_boundary R := by
    rcases lt_or_ge R 0 with hR | hR
    · simp [closedBall_eq_empty.2 hR]
    set d := Module.finrank ℝ E
    set V := μ.real (closedBall (0 : E) 1)
    have hV : 0 < V :=
      ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
    have hvol (s : ℝ) (hs : 0 ≤ s) : μ.real (closedBall (0 : E) s) = s ^ d * V :=
      Measure.addHaar_real_closedBall' μ 0 hs
    have hlim : Tendsto (fun t : ℝ ↦ 1 - (1 - R / t) ^ d) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun t : ℝ ↦ 1 - (1 - R / t) ^ d) atTop (𝓝 (1 - (1 - 0) ^ d)) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_id)).pow d)
      rwa [sub_zero, one_pow, sub_self] at h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop R] with t ht htR
    have h₁ : {x ∈ closedBall (0 : E) t | ¬ closedBall x R ⊆ closedBall 0 t} ⊆
        closedBall 0 t \ closedBall 0 (t - R) := fun x hx ↦
      ⟨hx.1, fun h ↦ hx.2 (closedBall_subset_closedBall' (by
        have := mem_closedBall.1 h
        linarith))⟩
    have h₂ : μ.real (closedBall (0 : E) t \ closedBall 0 (t - R)) =
        (t ^ d - (t - R) ^ d) * V := by
      rw [measureReal_sdiff (closedBall_subset_closedBall (by linarith))
        measurableSet_closedBall measure_closedBall_lt_top.ne,
        hvol t ht.le, hvol _ (by linarith)]
      ring
    have h₃ : 1 - R / t = (t - R) / t := by rw [sub_div, div_self ht.ne']
    rw [hvol t ht.le, h₃, div_pow, div_le_iff₀ (by positivity)]
    refine (measureReal_mono h₁ ((measure_mono Set.sdiff_subset).trans_lt
      measure_closedBall_lt_top).ne).trans_eq ?_
    rw [h₂]
    field_simp

end Example

/-! ## The pressure as a power series -/

section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {g : E → E → ℝ} {b C r : ℝ}
  {μ : Measure E}

/-- The coefficients of the pressure as a power series in the activity. -/
noncomputable def pressureCoeff (g : E → E → ℝ) (μ : Measure E) : ℕ → ℝ
  | 0 => 0
  | k + 1 => clusterCoeff g μ k [0] / (k + 1)

/-- The pressure, multiplied by the inverse temperature, as a function of the activity. -/
noncomputable def pressure (g : E → E → ℝ) (μ : Measure E) (z : ℂ) : ℂ :=
  ∑' k, (pressureCoeff g μ k : ℂ) * z ^ k

theorem summable_logBound (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : Real.exp 1 * (C * b ^ 2 * r) ≤ 1) :
    Summable fun k ↦ (Nat.casesOn k 0 fun k ↦ treeNumber 1 k * (C * b ^ 2) ^ k : ℝ) * r ^ k := by
  refine (summable_nat_add_iff 1).1 ?_
  convert (summable_treeNumber (by positivity) hr' 1).mul_left r using 2 with k
  simp only [mul_pow _ r, pow_succ]
  ring

variable [SigmaFinite μ]

/-- **Penrose's bound** for the coefficients of the Mayer series. -/
theorem abs_pressureCoeff_le (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C) (k : ℕ) :
    |pressureCoeff g μ (k + 1)| ≤
      ((k : ℝ) + 1) ^ (k - 1) / (k + 1)! * C ^ k * (b ^ 2) ^ (k - 1) := by
  have h₁ := abs_clusterCoeff_cons_le hg hμ (k := k) (x := 0) (L := []) (D := k - 1) (n := 0) rfl
    fun m L' hL' ↦ by
      have h₂ := abs_clusterCoeff_le hg hμ (k - m) L'
      have h₃ : 0 + (m : ℕ) + (k - m) - 1 = k - 1 := by have := m.is_lt; omega
      rwa [hL', h₃] at h₂
  rw [pressureCoeff, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
    div_le_iff₀ (by positivity)]
  refine h₁.trans_eq ?_
  rw [zero_add, treeNumber_one, Nat.factorial_succ]
  push_cast
  simp only [List.map_nil, List.prod_nil, one_mul]
  field_simp

theorem summable_abs_clusterCoeff_singleton (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (hr : 0 ≤ r) (hr' : Real.exp 1 * (C * b ^ 2 * r) ≤ 1) (x : E) :
    Summable fun k ↦ |clusterCoeff g μ k [x]| * r ^ k :=
  Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ mul_le_mul_of_nonneg_right (abs_clusterCoeff_le' hg hμ k [x]) (by positivity))
    (summable_bound hμ hr hr' 1)

/-- The pressure is analytic, and `z p'(z)` is the density of the gas. -/
theorem hasDerivAt_pressure (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (hr : Real.exp 1 * (C * b ^ 2 * r) ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    HasDerivAt (pressure g μ) (reducedCorrelation g μ z [0]) z :=
  hasDerivAt_tsum_pow (a := pressureCoeff g μ)
    (fun k ↦ by rw [pressureCoeff]; field_simp)
    (summable_abs_clusterCoeff_singleton hg hμ (pos_of_mem_ball hz).le hr 0) hz

/-- In a set which contains a large ball about the origin, the coefficients for the origin are close
to those in infinite volume. -/
theorem exists_radius_clusterCoeff (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ Λ : Set E, MeasurableSet Λ → closedBall 0 R ⊆ Λ →
      |clusterCoeff g (μ.restrict Λ) k [0] - clusterCoeff g μ k [0]| < ε := by
  by_contra! h
  choose Λ hΛm hΛ h using fun n : ℕ ↦ h n
  have h₁ := tendsto_clusterCoeff hg hμ (Eventually.of_forall hΛm) (fun x ↦ by
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
    exact hΛ n (mem_closedBall_zero_iff.2 ((Nat.le_ceil _).trans (by exact_mod_cast hn)))) k [0]
  have h₂ := (h₁.sub_const (clusterCoeff g μ k [0])).abs
  rw [sub_self, abs_zero] at h₂
  exact absurd (ge_of_tendsto h₂ (Eventually.of_forall h)) (not_le.2 hε)

end

/-! ## Translation invariant interactions -/

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {g : E → E → ℝ} {b C r : ℝ} {μ : Measure E} [SigmaFinite μ] [μ.IsAddRightInvariant]

theorem clusterCoeff_restrict_singleton (hg : ∀ a x y, g (x + a) (y + a) = g x y) (Λ : Set E)
    (x : E) (k : ℕ) : clusterCoeff g (μ.restrict Λ) k [x] =
      clusterCoeff g (μ.restrict ((· + x) ⁻¹' Λ)) k [0] := by
  have h := clusterCoeff_map (g := g) (MeasurableEquiv.addRight x)
    ((measurePreserving_add_right μ x).restrict_preimage_emb
      (MeasurableEquiv.addRight x).measurableEmbedding Λ) (fun y z ↦ hg x y z) k [0]
  simpa using h

theorem clusterCoeff_map_add (hg : ∀ a x y, g (x + a) (y + a) = g x y) (a : E) (k : ℕ)
    (L : List E) : clusterCoeff g μ k (L.map (· + a)) = clusterCoeff g μ k L :=
  clusterCoeff_map (MeasurableEquiv.addRight a) (measurePreserving_add_right μ a)
    (fun y z ↦ hg a y z) k L

/-- **The thermodynamic limit of the Mayer coefficients.** -/
theorem tendsto_logCoeff_div (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (htr : ∀ a x y, g (x + a) (y + a) = g x y) {ι : Type*} {l : Filter ι} {Λ : ι → Set E}
    (hΛ : IsVanHove μ l Λ) (k : ℕ) :
    Tendsto (fun i ↦ logCoeff g (μ.restrict (Λ i)) k / μ.real (Λ i)) l
      (𝓝 (pressureCoeff g μ k)) := by
  rcases k with _ | k
  · simpa [logCoeff, pressureCoeff] using tendsto_const_nhds
  suffices h : Tendsto (fun i ↦ (∫ x in Λ i, clusterCoeff g (μ.restrict (Λ i)) k [x] ∂μ) /
      μ.real (Λ i)) l (𝓝 (clusterCoeff g μ k [0])) by
    refine (h.div_const ((k : ℝ) + 1)).congr fun i ↦ ?_
    rw [logCoeff, div_right_comm]
  obtain ⟨M, hM₀, hM⟩ := exists_abs_clusterCoeff_le hg.abs_le C k 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_radius_clusterCoeff hg hμ k (half_pos hε)
  have h₁ : ∀ᶠ i in l, 2 * M * (μ.real {x ∈ Λ i | ¬ closedBall x R ⊆ Λ i} / μ.real (Λ i)) <
      ε / 2 := by
    have h₂ := (hΛ.tendsto_boundary R).const_mul (2 * M)
    rw [mul_zero] at h₂
    exact h₂.eventually_lt_const (half_pos hε)
  filter_upwards [hΛ.measurableSet, hΛ.measure_ne_zero, hΛ.measure_ne_top, h₁] with i him h₀ htop hi
  have : IsFiniteMeasure (μ.restrict (Λ i)) := isFiniteMeasure_restrict.2 htop
  have hpos : 0 < μ.real (Λ i) := ENNReal.toReal_pos h₀ htop
  set c := clusterCoeff g μ k [0]
  set f : E → ℝ := fun x ↦ clusterCoeff g (μ.restrict (Λ i)) k [x] with hf
  have hfi : Integrable f (μ.restrict (Λ i)) :=
    integrable_clusterCoeff_singleton hg (hμ.restrict _) k
  have hfm : Measurable f := by
    simpa [Function.comp_def] using (measurableOnTuples_clusterCoeff hg.measurable
      (μ.restrict (Λ i)) k 1).comp
        (measurable_pi_iff.2 fun _ ↦ measurable_id : Measurable fun (x : E) (_ : Fin 1) ↦ x)
  -- the points near the boundary
  set S : Set E := {x | ε / 2 ≤ |f x - c|} with hS
  have hSm : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hfm.sub_const c))
  have hSsub : Λ i ∩ S ⊆ {x ∈ Λ i | ¬ closedBall x R ⊆ Λ i} := by
    refine fun x hx ↦ ⟨hx.1, fun h ↦ ?_⟩
    refine absurd (hR ((· + x) ⁻¹' Λ i) (measurable_add_const x him) fun y hy ↦ h ?_)
      (not_lt.2 ?_)
    · simpa [dist_eq_norm] using mem_closedBall_zero_iff.1 hy
    · rw [← clusterCoeff_restrict_singleton htr]
      exact hx.2
  have h₂ (x : E) : |f x - c| ≤ ε / 2 + S.indicator (fun _ ↦ 2 * M) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have h₃ := hM (μ.restrict (Λ i)) (hμ.restrict _) [x] rfl
      have h₄ := hM μ hμ [0] rfl
      have h₅ := abs_sub (f x) c
      linarith
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact (not_le.1 hx).le
  have h₃ : |∫ x in Λ i, (f x - c) ∂μ| ≤
      ε / 2 * μ.real (Λ i) + 2 * M * μ.real {x ∈ Λ i | ¬ closedBall x R ⊆ Λ i} := by
    have h₄ : Integrable (fun x ↦ ε / 2 + S.indicator (fun _ ↦ 2 * M) x) (μ.restrict (Λ i)) :=
      (integrable_const _).add ((integrable_const _).indicator hSm)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le h₄ (Eventually.of_forall h₂)).trans ?_
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hSm),
      integral_indicator_const _ hSm, integral_const, smul_eq_mul, smul_eq_mul,
      measureReal_restrict_apply hSm, measureReal_restrict_apply_univ, mul_comm (μ.real (Λ i)),
      mul_comm _ (2 * M), Set.inter_comm]
    gcongr
    exact ne_top_of_le_ne_top htop (measure_mono fun x hx ↦ hx.1)
  rw [integral_sub hfi (integrable_const _), integral_const, smul_eq_mul,
    measureReal_restrict_apply_univ] at h₃
  rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  rw [mul_div_assoc', div_lt_iff₀ hpos] at hi
  linarith

/-- **The pressure in the thermodynamic limit**, uniformly for complex activities in a closed
disc. -/
theorem tendstoUniformlyOn_logPartition_div (hg : IsStableFactor g b) (hμ : IsRegularFactor g μ C)
    (htr : ∀ a x y, g (x + a) (y + a) = g x y) (hr : 0 ≤ r)
    (hr' : Real.exp 1 * (C * b ^ 2 * r) ≤ 1) {ι : Type*} {l : Filter ι} {Λ : ι → Set E}
    (hΛ : IsVanHove μ l Λ) :
    TendstoUniformlyOn (fun i z ↦ logPartition g (μ.restrict (Λ i)) z / μ.real (Λ i))
      (pressure g μ) l (closedBall 0 r) := by
  have h₁ := tendstoUniformlyOn_tsum_pow (l := l)
    (a := fun i k ↦ logCoeff g (μ.restrict (Λ i)) k / μ.real (Λ i))
    hr (summable_logBound hμ.nonneg hr hr') ?_ (tendsto_logCoeff_div hg hμ htr hΛ)
  · refine h₁.congr (Eventually.of_forall fun i z _ ↦ ?_)
    dsimp only
    rw [logPartition, ← tsum_div_const]
    refine tsum_congr fun k ↦ ?_
    push_cast
    ring
  · filter_upwards [hΛ.measure_ne_zero, hΛ.measure_ne_top] with i h₀ htop k
    have : IsFiniteMeasure (μ.restrict (Λ i)) := isFiniteMeasure_restrict.2 htop
    have hpos : 0 < μ.real (Λ i) := ENNReal.toReal_pos h₀ htop
    rcases k with _ | k
    · simp [logCoeff]
    · have h₂ := abs_integral_clusterCoeff_le hg (hμ.restrict (Λ i)) k
      rw [measureReal_restrict_apply_univ] at h₂
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      refine le_trans ?_ h₂
      rw [← logCoeff_succ, abs_mul]
      refine le_mul_of_one_le_left (abs_nonneg _) ?_
      rw [abs_of_nonneg (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end TruthMines.Core.Probability.StatMech.ContinuousGas
