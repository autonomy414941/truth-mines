module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import TruthMines.Core.Probability.StatMech.Loewner.DrivingStability
public import TruthMines.Core.Probability.StatMech.Loewner.PathSpace

/-!
# Differential equations with additive noise

Let `b : E → E` be a bounded Lipschitz vector field, and let `β : ℝ → E` be continuous. The equation

`Z_t = z + ∫₀ᵗ b (Z_s) ds + β_t`

has exactly one continuous solution (`IsNoiseSolution`, `isNoiseSolution_noiseFlow`,
`IsNoiseSolution.eqOn`), because `Z - β` solves an ordinary differential equation. No stochastic
integral is needed. The solution depends continuously on `z` and `β`
(`IsNoiseSolution.norm_sub_le`).

For a path `B : C(ℝ≥0, ℝ)` and a vector `v`, let `β_t = (B_t - B_0) v` (`noise`). Then the value at
time `t` is a continuous function of `z` and `B` (`continuous_noiseFlow`), it depends on `B` only up
to time `t` (`noiseFlow_stopPath`), and the solution starts afresh at each time
(`noiseFlow_add`).

Reference: D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
Chapter IX.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E} {β γ : ℝ → E}
  {z w : E} {Z W : ℝ → E} {s t T M η : ℝ} {Λ : ℝ≥0}

/-- `Z` is continuous on `[0, T]` and solves `Z_t = z + ∫₀ᵗ b (Z_s) ds + β_t` there. -/
structure IsNoiseSolution (b : E → E) (β : ℝ → E) (T : ℝ) (z : E) (Z : ℝ → E) : Prop where
  continuousOn : ContinuousOn Z (Icc 0 T)
  eq_add : ∀ t ∈ Icc 0 T, Z t = z + (∫ s in (0 : ℝ)..t, b (Z s)) + β t

namespace IsNoiseSolution

theorem mono (hZ : IsNoiseSolution b β T z Z) (h : t ≤ T) : IsNoiseSolution b β t z Z where
  continuousOn := hZ.continuousOn.mono (Icc_subset_Icc_right h)
  eq_add s hs := hZ.eq_add s ⟨hs.1, hs.2.trans h⟩

theorem congr (hZ : IsNoiseSolution b β T z Z) (h : EqOn W Z (Icc 0 T)) :
    IsNoiseSolution b β T z W where
  continuousOn := hZ.continuousOn.congr h
  eq_add t ht := by
    rw [h ht, hZ.eq_add t ht]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [h ⟨hs.1, hs.2.trans ht.2⟩]

/-- A continuous linear map which intertwines the vector fields maps solutions to solutions. -/
theorem map [CompleteSpace E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {a : G → G} (hZ : IsNoiseSolution b β T z Z) (L : E →L[ℝ] G)
    (hb : ContinuousOn (fun r ↦ b (Z r)) (Icc 0 T))
    (ha : ∀ r ∈ Icc 0 T, a (L (Z r)) = L (b (Z r))) :
    IsNoiseSolution a (fun r ↦ L (β r)) T (L z) (fun r ↦ L (Z r)) where
  continuousOn := L.continuous.comp_continuousOn hZ.continuousOn
  eq_add t ht := by
    have h1 : IntervalIntegrable (fun r ↦ b (Z r)) volume 0 t :=
      (hb.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [hZ.eq_add t ht, map_add, map_add, ← L.intervalIntegral_comp_comm h1]
    congr 2
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr
    exact (ha r ⟨hr.1, hr.2.trans ht.2⟩).symm

theorem congr_noise (hZ : IsNoiseSolution b β T z Z) (h : EqOn γ β (Icc 0 T)) :
    IsNoiseSolution b γ T z Z where
  continuousOn := hZ.continuousOn
  eq_add t ht := by rw [h ht, hZ.eq_add t ht]

theorem intervalIntegrable (hZ : IsNoiseSolution b β T z Z) (hb : Continuous b) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun r ↦ b (Z r)) volume s t :=
  ((hb.comp_continuousOn hZ.continuousOn).mono
    ((ordConnected_Icc.uIcc_subset hs ht))).intervalIntegrable

/-- Without the noise, a solution solves an ordinary differential equation. -/
theorem hasDerivWithinAt [CompleteSpace E] (hZ : IsNoiseSolution b β T z Z)
    (hb : ContinuousOn (fun r ↦ b (Z r)) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ Z r - β r) (b (Z t)) (Icc 0 T) t := by
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  have hc : Continuous fun r ↦ b (Z (projIcc 0 T hT r)) :=
    (continuousOn_iff_continuous_domRestrict.1 hb).comp continuous_projIcc
  have h1 : HasDerivAt (fun r ↦ z + ∫ s in (0 : ℝ)..r, b (Z (projIcc 0 T hT s)))
      (b (Z (projIcc 0 T hT t))) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add z
  have h2 : EqOn (fun r ↦ Z r - β r) (fun r ↦ z + ∫ s in (0 : ℝ)..r, b (Z (projIcc 0 T hT s)))
      (Icc 0 T) := by
    intro r hr
    simp only
    rw [hZ.eq_add r hr, add_sub_cancel_right]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    rw [projIcc_of_mem hT ⟨hs.1, hs.2.trans hr.2⟩]
  rw [projIcc_of_mem hT ht] at h1
  exact h1.hasDerivWithinAt.congr h2 (h2 ht)

/-- The solution depends continuously on the starting point and on the noise. -/
theorem norm_sub_le [CompleteSpace E] (hZ : IsNoiseSolution b β T z Z)
    (hW : IsNoiseSolution b γ T w W) (hb : LipschitzWith Λ b) (hβ : ContinuousOn β (Icc 0 T))
    (hγ : ContinuousOn γ (Icc 0 T)) (hη : ∀ r ∈ Icc 0 T, ‖β r - γ r‖ ≤ η) (ht : t ∈ Icc 0 T) :
    ‖Z t - W t‖ ≤ (‖z - w‖ + η) * Real.exp (Λ * t) := by
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 h0)
  have hZ0 : Z 0 - β 0 = z := by rw [hZ.eq_add 0 h0]; simp
  have hW0 : W 0 - γ 0 = w := by rw [hW.eq_add 0 h0]; simp
  have hmem {r : ℝ} (hr : r ∈ Ico 0 T) : Icc 0 T ∈ 𝓝[Ici r] r :=
    mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc_left hr.1)
  have key := dist_le_of_approx_trajectories_ODE (v := fun r x ↦ b (x + β r)) (K := Λ)
    (f := fun r ↦ Z r - β r) (g := fun r ↦ W r - γ r) (f' := fun r ↦ b (Z r))
    (g' := fun r ↦ b (W r)) (a := 0) (b := T) (εf := 0) (εg := Λ * η) (δ := ‖z - w‖)
    (fun r ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa using hb.dist_le_mul (x + β r) (y + β r))
    (hZ.continuousOn.sub hβ)
    (fun r hr ↦ (hZ.hasDerivWithinAt (hb.continuous.comp_continuousOn hZ.continuousOn)
      ⟨hr.1, hr.2.le⟩).mono_of_mem_nhdsWithin (hmem hr))
    (fun r _ ↦ by simp)
    (hW.continuousOn.sub hγ)
    (fun r hr ↦ (hW.hasDerivWithinAt (hb.continuous.comp_continuousOn hW.continuousOn)
      ⟨hr.1, hr.2.le⟩).mono_of_mem_nhdsWithin (hmem hr))
    (fun r hr ↦ by
      refine (hb.dist_le_mul _ _).trans ?_
      gcongr
      rw [dist_eq_norm, show W r - (W r - γ r + β r) = -(β r - γ r) by abel, norm_neg]
      exact hη r ⟨hr.1, hr.2.le⟩)
    (by rw [hZ0, hW0, dist_eq_norm]) t ht
  have hbd : gronwallBound ‖z - w‖ Λ (0 + Λ * η) (t - 0) ≤
      ‖z - w‖ * Real.exp (Λ * t) + η * (Real.exp (Λ * t) - 1) := by
    rcases eq_or_ne (Λ : ℝ) 0 with h | h
    · simp [h, gronwallBound_K0]
    · rw [gronwallBound_of_K_ne_0 h]
      apply le_of_eq
      field_simp
      simp only [zero_add, sub_zero]
      ring
  calc ‖Z t - W t‖ = ‖((Z t - β t) - (W t - γ t)) + (β t - γ t)‖ := by congr 1; abel
    _ ≤ ‖(Z t - β t) - (W t - γ t)‖ + ‖β t - γ t‖ := norm_add_le _ _
    _ ≤ (‖z - w‖ * Real.exp (Λ * t) + η * (Real.exp (Λ * t) - 1)) + η := by
        gcongr
        · rw [← dist_eq_norm]; exact key.trans hbd
        · exact hη t ht
    _ = _ := by ring

/-- There is at most one solution. -/
theorem eqOn [CompleteSpace E] (hZ : IsNoiseSolution b β T z Z) (hW : IsNoiseSolution b β T z W)
    (hb : LipschitzWith Λ b) (hβ : ContinuousOn β (Icc 0 T)) : EqOn Z W (Icc 0 T) := fun t ht ↦ by
  have := hZ.norm_sub_le hW hb hβ hβ (η := 0) (fun r _ ↦ by simp) ht
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  simpa using this

/-- After time `s`, a solution solves the equation with the later part of the noise. -/
theorem shift (hZ : IsNoiseSolution b β (s + T) z Z) (hb : Continuous b) (hs : 0 ≤ s)
    (hT : 0 ≤ T) :
    IsNoiseSolution b (fun r ↦ β (s + r) - β s) T (Z s) (fun r ↦ Z (s + r)) where
  continuousOn := hZ.continuousOn.comp (by fun_prop) fun r hr ↦
    ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩
  eq_add t ht := by
    have h1 : s ∈ Icc 0 (s + T) := ⟨hs, by linarith⟩
    have h2 : s + t ∈ Icc 0 (s + T) := ⟨add_nonneg hs ht.1, by linarith [ht.2]⟩
    have h0 : (0 : ℝ) ∈ Icc 0 (s + T) := ⟨le_rfl, by linarith⟩
    rw [hZ.eq_add _ h2, hZ.eq_add _ h1,
      ← intervalIntegral.integral_add_adjacent_intervals (hZ.intervalIntegrable hb h0 h1)
        (hZ.intervalIntegrable hb h1 h2),
      intervalIntegral.integral_comp_add_left (fun r ↦ b (Z r)) s, add_zero]
    abel

end IsNoiseSolution

/-- Solutions exist on every bounded interval if the vector field is Lipschitz and bounded. -/
theorem exists_isNoiseSolution [CompleteSpace E] (hb : LipschitzWith Λ b) (hM : ∀ x, ‖b x‖ ≤ M)
    (hβ : Continuous β) (T : ℝ) (z : E) : ∃ Z, IsNoiseSolution b β T z Z := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, by simp [Icc_eq_empty (not_le.2 hT)], by simp [Icc_eq_empty (not_le.2 hT)]⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hP : IsPicardLindelof (fun r x ↦ b (x + β r)) (⟨0, le_rfl, hT⟩ : Icc 0 T) z
      ⟨M * T, by positivity⟩ 0 ⟨M, hM0⟩ Λ :=
    { lipschitzOnWith := fun r _ ↦ (LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa using hb.dist_le_mul (x + β r) (y + β r)).lipschitzOnWith
      continuousOn := fun x _ ↦ by
        have := hb.continuous
        fun_prop
      norm_le := fun r _ x _ ↦ hM _
      mul_max_le := by
        simp only [sub_zero, sub_self, max_eq_left hT, NNReal.coe_zero]
        exact le_rfl }
  obtain ⟨y, hy0, hy⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hyc : ContinuousOn y (Icc 0 T) := fun r hr ↦ (hy r hr).continuousWithinAt
  refine ⟨fun r ↦ y r + β r, hyc.add hβ.continuousOn, fun t ht ↦ ?_⟩
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hint : ∫ s in (0 : ℝ)..t, b (y s + β s) = y t - y 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hyc.mono (Icc_subset_Icc_right ht.2)) (fun r hr ↦ ?_) ?_
    · exact (hy r ⟨hr.1.le, hr.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))
    · exact ((hb.continuous.comp_continuousOn (hyc.add hβ.continuousOn)).mono
        hsub).intervalIntegrable
  rw [hint, hy0]
  simp

open Classical in
/-- The value at time `t` of the solution of `Z_t = z + ∫₀ᵗ b (Z_s) ds + β_t`. The value is `0` if
there is no solution on `[0, t]`. -/
noncomputable def noiseFlow (b : E → E) (β : ℝ → E) (z : E) (t : ℝ) : E :=
  if h : ∃ Z, IsNoiseSolution b β t z Z then h.choose t else 0

section Flow

variable [CompleteSpace E]

theorem IsNoiseSolution.noiseFlow_eq (hZ : IsNoiseSolution b β T z Z) (hb : LipschitzWith Λ b)
    (hβ : ContinuousOn β (Icc 0 T)) (ht : t ∈ Icc 0 T) : noiseFlow b β z t = Z t := by
  have h : ∃ Z, IsNoiseSolution b β t z Z := ⟨Z, hZ.mono ht.2⟩
  rw [noiseFlow, dite_eq_left h]
  exact h.choose_spec.eqOn (hZ.mono ht.2) hb (hβ.mono (Icc_subset_Icc_right ht.2)) ⟨ht.1, le_rfl⟩

theorem isNoiseSolution_noiseFlow (hb : LipschitzWith Λ b) (hM : ∀ x, ‖b x‖ ≤ M)
    (hβ : Continuous β) (T : ℝ) (z : E) : IsNoiseSolution b β T z (noiseFlow b β z) := by
  obtain ⟨Z, hZ⟩ := exists_isNoiseSolution hb hM hβ T z
  exact hZ.congr fun t ht ↦ hZ.noiseFlow_eq hb hβ.continuousOn ht

/-- The noise `(B_t - B_0) v` of a path `B` in the direction `v`. -/
def noise (v : E) (B : C(ℝ≥0, ℝ)) (t : ℝ) : E := (drivingExt B t - B 0) • v

omit [CompleteSpace E] in
theorem continuous_noise (v : E) (B : C(ℝ≥0, ℝ)) : Continuous (noise v B) :=
  ((continuous_drivingExt B).sub continuous_const).smul continuous_const

omit [CompleteSpace E] in
theorem noise_coe (v : E) (B : C(ℝ≥0, ℝ)) (t : ℝ≥0) : noise v B t = (B t - B 0) • v := by
  rw [noise, drivingExt_coe]

omit [CompleteSpace E] in
theorem noise_zero (v : E) (B : C(ℝ≥0, ℝ)) : noise v B 0 = 0 := by simpa using noise_coe v B 0

/-- The solution at time `t` is a continuous function of the starting point and of the path. -/
theorem continuous_noiseFlow (hb : LipschitzWith Λ b) (hM : ∀ x, ‖b x‖ ≤ M) (v : E) (t : ℝ≥0) :
    Continuous fun p : C(ℝ≥0, ℝ) × E ↦ noiseFlow b (noise v p.1) p.2 t := by
  rw [continuous_iff_continuousAt]
  rintro ⟨B, z⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  -- `δ (1 + 2 ‖v‖) e^{Λ t} < ε`
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, (δ + 2 * δ * ‖v‖) * Real.exp (Λ * t) < ε := by
    have hc : Tendsto (fun δ : ℝ ↦ (δ + 2 * δ * ‖v‖) * Real.exp (Λ * t)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ ↦ (δ + 2 * δ * ‖v‖) * Real.exp (Λ * t) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := ((hc.eventually_lt_const hε).and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  have h1 : ∀ᶠ B' in 𝓝 B, ∀ r ∈ Icc 0 t, dist (B r) (B' r) < δ :=
    Metric.tendstoUniformlyOn_iff.1
      ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn (f := B)).1 tendsto_id
        (Icc 0 t) isCompact_Icc) δ hδ
  have h2 : ∀ᶠ z' in 𝓝 z, ‖z - z'‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds z hδ] with z' hz'
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hz'
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with ⟨B', z'⟩ ⟨hB, hz⟩
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) t := ⟨t.2, le_rfl⟩
  rw [dist_comm, dist_eq_norm]
  refine ((isNoiseSolution_noiseFlow hb hM (continuous_noise v B) t z).norm_sub_le
    (isNoiseSolution_noiseFlow hb hM (continuous_noise v B') t z') hb
    (continuous_noise v B).continuousOn (continuous_noise v B').continuousOn (η := 2 * δ * ‖v‖)
    (fun r hr ↦ ?_) ht).trans_lt (lt_of_le_of_lt ?_ hδε)
  · lift r to ℝ≥0 using hr.1
    rw [noise_coe, noise_coe, ← sub_smul, norm_smul]
    gcongr
    have h3 := hB r ⟨zero_le, NNReal.coe_le_coe.1 hr.2⟩
    have h4 := hB 0 ⟨le_rfl, zero_le⟩
    rw [Real.dist_eq] at h3 h4
    rw [Real.norm_eq_abs, show B r - B 0 - (B' r - B' 0) = (B r - B' r) - (B 0 - B' 0) by ring]
    exact (abs_sub _ _).trans (by linarith)
  · gcongr

/-- The solution at time `t` depends on the path only up to time `t`. -/
theorem noiseFlow_stopPath (hb : LipschitzWith Λ b) (hM : ∀ x, ‖b x‖ ≤ M) (v : E)
    (B : C(ℝ≥0, ℝ)) (z : E) {s t : ℝ≥0} (hst : s ≤ t) :
    noiseFlow b (noise v (stopPath t B)) z s = noiseFlow b (noise v B) z s := by
  refine (((isNoiseSolution_noiseFlow hb hM (continuous_noise v B) t z).congr_noise
    fun r hr ↦ ?_).noiseFlow_eq hb (continuous_noise v _).continuousOn ⟨s.2, hst⟩)
  lift r to ℝ≥0 using hr.1
  rw [noise_coe, noise_coe, stopPath_apply, stopPath_apply, min_eq_left (NNReal.coe_le_coe.1 hr.2),
    min_eq_left zero_le]

/-- The solution starts afresh at each time. -/
theorem noiseFlow_add (hb : LipschitzWith Λ b) (hM : ∀ x, ‖b x‖ ≤ M) (v : E) (B : C(ℝ≥0, ℝ))
    (z : E) (s t : ℝ≥0) :
    noiseFlow b (noise v B) z ((s + t : ℝ≥0) : ℝ) =
      noiseFlow b (noise v (shiftPath s B)) (noiseFlow b (noise v B) z s) t := by
  have h := isNoiseSolution_noiseFlow hb hM (continuous_noise v B) (s + t : ℝ≥0) z
  rw [NNReal.coe_add] at h ⊢
  refine (((h.shift hb.continuous s.2 t.2).congr_noise fun r hr ↦ ?_).noiseFlow_eq hb
    (continuous_noise v _).continuousOn ⟨t.2, le_rfl⟩).symm
  lift r to ℝ≥0 using hr.1
  rw [noise_coe, ← NNReal.coe_add, noise_coe, noise_coe, ← sub_smul, shiftPath_apply,
    shiftPath_apply]
  simp

end Flow

end TruthMines.Core.Probability.StatMech
