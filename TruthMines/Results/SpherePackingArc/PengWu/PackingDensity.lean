/-
SPDX-License-Identifier: CC-BY-4.0
Adapted from PackingDensity.lean by Qian Peng and Peiwei Wu (2026),
Sphere packing and a strict asymptotic bound for the Hermite constant, v1.2.0.
Source https://doi.org/10.5281/zenodo.25408059
License https://creativecommons.org/licenses/by/4.0/
Module paths, namespace and documentation changed. See NOTICE.md in this directory.
Kept density bounds and periodic approximation. Removed the original asymptotic comparisons.
-/
module

public import TruthMines.Results.SpherePackingArc.PengWu.OneSidedGap
public import TruthMines.Results.SpherePackingArc.PengWu.GaussianPoisson
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Approximation by periodic packings and bounds on the density
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Real RealInnerProductSpace

namespace SpherePackingPW

/-! ### 2. Ball & Cube Volumes and Periodic Approximation of Unrestricted Packings -/

lemma volume_real_ball_eq {n : ℕ} (x : Euc n) {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.ball x R) = unitBallVol n * R ^ n := by
  unfold unitBallVol Measure.real
  by_cases hn : n = 0
  · subst hn
    have hball_eq : Metric.ball x R = Set.univ := by
      ext y; simp [Metric.mem_ball, Subsingleton.elim y x, hR]
    have hball1 : Metric.ball (0 : Euc 0) 1 = Set.univ := by
      ext y; simp [Metric.mem_ball, Subsingleton.elim y 0]
    rw [hball_eq, hball1, pow_zero, mul_one]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have : Nontrivial (Euc n) := inferInstance
    rw [Measure.addHaar_ball volume x hR.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le n), mul_comm]

lemma volume_real_cube {n : ℕ} (a : Fin n → ℝ) {S : ℝ} (hS : 0 ≤ S) :
    volume.real {y : Euc n | ∀ i : Fin n, a i ≤ y i ∧ y i < a i + S} = S ^ n := by
  have hset : {y : Euc n | ∀ i : Fin n, a i ≤ y i ∧ y i < a i + S} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.univ.pi (fun i : Fin n => Set.Ico (a i) (a i + S)) := by
    ext y; simp [Set.mem_Ico]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measureReal_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  rw [Measure.real, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal hS]

lemma cube_measurableSet {n : ℕ} (a : Fin n → ℝ) (S : ℝ) :
    MeasurableSet {y : Euc n | ∀ i : Fin n, a i ≤ y i ∧ y i < a i + S} := by
  have hset : {y : Euc n | ∀ i : Fin n, a i ≤ y i ∧ y i < a i + S} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.univ.pi (fun i : Fin n => Set.Ico (a i) (a i + S)) := by
    ext y; simp [Set.mem_Ico]
  rw [hset]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable

lemma norm_sub_le_mul_sqrt_of_coord_le {n : ℕ} {x y : Euc n} {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ i : Fin n, |x i - y i| ≤ S) :
    ‖x - y‖ ≤ S * Real.sqrt (n : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (x - y)), ← Real.sqrt_sq (mul_nonneg hS (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin n, ‖(x - y) i‖ ^ 2
      = ∑ i : Fin n, |x i - y i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Real.norm_eq_abs]
    _ ≤ ∑ _ : Fin n, S ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = S ^ 2 * (n : ℝ) := by simp [mul_comm]

lemma packingUpperDensity_le_one {n : ℕ} (r : ℝ) (X : Set (Euc n)) :
    packingUpperDensity r X ≤ 1 := by
  unfold packingUpperDensity
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun _ =>
      div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  have hvol_pos : 0 < volume.real (Metric.ball (0 : Euc n) R) := by
    rw [volume_real_ball_eq 0 hR]
    exact mul_pos (unitBallVol_pos n) (pow_pos hR n)
  rw [div_le_one hvol_pos]
  exact MeasureTheory.measureReal_mono Set.inter_subset_left Metric.isBounded_ball.measure_lt_top.ne

/-- Every packing `X` of minimum distance `r > 0` has finitely many centers inside any ball `B(0, M)`. -/
lemma packing_inter_ball_finite {n : ℕ} {r : ℝ} {X : Set (Euc n)} (hX : IsPacking r X)
    {M : ℝ} (_hM : 0 ≤ M) :
    (X ∩ Metric.ball (0 : Euc n) M).Finite := by
  by_contra hinf
  have hvol_ball : 0 < unitBallVol n * (r / 2) ^ n := mul_pos (unitBallVol_pos n) (pow_pos (half_pos hX.1) n)
  let N : ℕ := Nat.floor (volume.real (Metric.ball (0 : Euc n) (M + r / 2)) / (unitBallVol n * (r / 2) ^ n)) + 1
  rcases Set.Infinite.exists_subset_card_eq hinf N with ⟨F, hF_sub, hF_card⟩
  have hdisj : Set.PairwiseDisjoint (F : Set (Euc n)) (fun x => Metric.ball x (r / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have hxX : x ∈ X := (hF_sub hx).1
    have hyX : y ∈ X := (hF_sub hy).1
    have hdist : r ≤ ‖x - y‖ := hX.2 x hxX y hyX hxy
    have h1 : ‖x - z‖ < r / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzx
    have h2 : ‖z - y‖ < r / 2 := by simpa [dist_eq_norm] using hzy
    have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
    linarith
  have hsub : (⋃ x ∈ F, Metric.ball x (r / 2)) ⊆ Metric.ball (0 : Euc n) (M + r / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
    rcases hz with ⟨x, hxF, hzx⟩
    have hxM : ‖x‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using (hF_sub hxF).2
    have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
    linarith
  have hvol_eq : volume.real (⋃ x ∈ F, Metric.ball x (r / 2)) =
      (F.card : ℝ) * (unitBallVol n * (r / 2) ^ n) := by
    rw [MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)
      (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)]
    simp only [volume_real_ball_eq _ (half_pos hX.1), Finset.sum_const, nsmul_eq_mul]
  have hle : (N : ℝ) * (unitBallVol n * (r / 2) ^ n) ≤ volume.real (Metric.ball (0 : Euc n) (M + r / 2)) := by
    rw [← hF_card, ← hvol_eq]
    exact MeasureTheory.measureReal_mono hsub Metric.isBounded_ball.measure_lt_top.ne
  have hlt : volume.real (Metric.ball (0 : Euc n) (M + r / 2)) / (unitBallVol n * (r / 2) ^ n) < (N : ℝ) := by
    dsimp only [N]
    exact_mod_cast Nat.lt_floor_add_one _
  have hgt := (div_lt_iff₀ hvol_ball).mp hlt
  linarith

/-- **Section 8 (Periodic approximation of unrestricted packings)**:
For every `n ≥ 1`, every `r`-packing `X` with positive upper density, and every `ε ∈ (0, 1)`,
there exist `S > 0` and a nonempty finite `T_pts` that is `r`-separated modulo
`scaleLattice (S + r) (stdLattice n)` with periodic density at least `(1 - ε) * packingUpperDensity r X`. -/
theorem periodic_approx_packing {n : ℕ} (hn : 1 ≤ n) {r : ℝ} {X : Set (Euc n)}
    (hX : IsPacking r X) (hδ_pos : 0 < packingUpperDensity r X) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (S : ℝ) (T_pts : Finset (Euc n)), 0 < S ∧ T_pts.Nonempty ∧
      (∀ v ∈ scaleLattice (S + r) (stdLattice n), ∀ x ∈ T_pts, ∀ y ∈ T_pts,
        (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖) ∧
      (1 - ε) * packingUpperDensity r X ≤
        (T_pts.card : ℝ) * unitBallVol n * (r / 2) ^ n / (S + r) ^ n := by
  have hr : 0 < r := hX.1
  let δ := packingUpperDensity r X
  -- Choose `η ∈ (0, 1/2)` with `(1 - ε) ≤ (1 - η)^3`:
  have hη_ex : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 1 - ε ≤ (1 - η) ^ 3 := by
    have hcont : ContinuousAt (fun η : ℝ => (1 - η) ^ 3) 0 := by fun_prop
    have hlt : 1 - ε < (1 - (0 : ℝ)) ^ 3 := by norm_num; linarith
    rcases (Metric.continuousAt_iff.mp hcont) ((1 - (1 - ε)) / 2) (by linarith) with ⟨d, hd, hball⟩
    let η := min (d / 2) (1 / 2)
    refine ⟨η, lt_min (half_pos hd) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
    have hdist : dist η 0 < d := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hd) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd)
    have hval := hball hdist
    rw [Real.dist_eq] at hval
    have := (abs_lt.mp hval).1
    norm_num at this; linarith
  rcases hη_ex with ⟨η, hη0, hη1, hη3⟩
  -- Choose `S > 0` with `(S / (S + r))^n ≥ 1 - η`:
  have hS_lim : Tendsto (fun S : ℝ => (S / (S + r)) ^ n) atTop (𝓝 ((1 : ℝ) ^ n)) := by
    have h1 : Tendsto (fun S : ℝ => 1 / (1 + r / S)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    simp only [add_zero, div_one] at h1
    refine (h1.pow n).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with S hS
    congr 1; field_simp [hS.ne', (show S + r ≠ 0 by linarith)]
  rw [one_pow] at hS_lim
  rcases ((hS_lim.eventually (Ioi_mem_nhds (show 1 - η < 1 by linarith))).and
    (Filter.eventually_gt_atTop (0 : ℝ))).exists with ⟨S, hS_ratio, hS_pos⟩
  -- Choose `R₀ > 0` so for `R ≥ R₀`, `(R / (R + r / 2 + S * √n))^n ≥ 1 - η`:
  let C_shift : ℝ := r / 2 + S * Real.sqrt (n : ℝ)
  have hC_pos : 0 < C_shift := by dsimp only [C_shift]; positivity
  have hR_lim : Tendsto (fun R : ℝ => (R / (R + C_shift)) ^ n) atTop (𝓝 ((1 : ℝ) ^ n)) := by
    have h1 : Tendsto (fun R : ℝ => 1 / (1 + C_shift / R)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    simp only [add_zero, div_one] at h1
    refine (h1.pow n).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    congr 1; field_simp [hR.ne', (show R + C_shift ≠ 0 by linarith)]
  rw [one_pow] at hR_lim
  have hR_ev : ∀ᶠ R : ℝ in atTop, 1 - η < (R / (R + C_shift)) ^ n ∧ 0 < R :=
    (hR_lim.eventually (Ioi_mem_nhds (show 1 - η < 1 by linarith))).and (Filter.eventually_gt_atTop 0)
  -- Extract `R` from `limsup` exceeding `(1 - η) * δ`:
  have hfreq : ∃ᶠ R : ℝ in atTop,
      (1 - η) * δ < volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) /
        volume.real (Metric.ball (0 : Euc n) R) := by
    refine Filter.frequently_lt_of_lt_limsup ?_ (show (1 - η) * δ < packingUpperDensity r X by nlinarith)
    exact Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun _ =>
      div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg
  rcases (hfreq.and_eventually hR_ev).exists with ⟨R, hR_dens, hR_ratio, hR_pos⟩
  -- Partition `F = X ∩ B(0, R + r/2)` into `S`-cubes `Q_k`:
  have hXR_fin : (X ∩ Metric.ball (0 : Euc n) (R + r / 2)).Finite :=
    packing_inter_ball_finite hX (by linarith)
  let F : Finset (Euc n) := hXR_fin.toFinset
  have hF_sub : ∀ x ∈ F, x ∈ X ∧ ‖x‖ < R + r / 2 := fun x hx => by
    have hmem := hXR_fin.mem_toFinset.mp hx
    exact ⟨hmem.1, by simpa [Metric.mem_ball, dist_zero_right] using hmem.2⟩
  have hcov : Metric.ball (0 : Euc n) R ∩ (⋃ x ∈ X, Metric.ball x (r / 2)) ⊆
      ⋃ x ∈ F, Metric.ball x (r / 2) := by
    intro y hy
    rcases hy with ⟨hyR, hyU⟩
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hyR hyU ⊢
    rcases hyU with ⟨x, hxX, hyx⟩
    refine ⟨x, hXR_fin.mem_toFinset.mpr ⟨hxX, ?_⟩, hyx⟩
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖x‖ ≤ ‖y - x‖ + ‖y‖ := by
      have := norm_add_le (x - y) y
      rwa [sub_add_cancel, norm_sub_rev] at this
    linarith
  have hF_disj : Set.PairwiseDisjoint (F : Set (Euc n)) (fun x => Metric.ball x (r / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have hdist : r ≤ ‖x - y‖ := hX.2 x (hF_sub x hx).1 y (hF_sub y hy).1 hxy
    have h1 : ‖x - z‖ < r / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzx
    have h2 : ‖z - y‖ < r / 2 := by simpa [dist_eq_norm] using hzy
    have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
    linarith
  have hvol_le_F : volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) ≤
      (F.card : ℝ) * (unitBallVol n * (r / 2) ^ n) := by
    calc volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2))
        ≤ volume.real (⋃ x ∈ F, Metric.ball x (r / 2)) :=
          MeasureTheory.measureReal_mono hcov
            ((lt_of_le_of_lt (measure_biUnion_finset_le F _)
              (ENNReal.sum_lt_top.mpr fun _ _ => Metric.isBounded_ball.measure_lt_top)).ne)
      _ = (F.card : ℝ) * (unitBallVol n * (r / 2) ^ n) := by
          rw [MeasureTheory.measureReal_biUnion_finset hF_disj
            (fun _ _ => Metric.isOpen_ball.measurableSet)
            (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)]
          simp only [volume_real_ball_eq _ (half_pos hr), Finset.sum_const, nsmul_eq_mul]
  have hF_nonempty : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.card_empty, Nat.cast_zero, zero_mul] at hvol_le_F
    have hvolR : 0 < volume.real (Metric.ball (0 : Euc n) R) := by
      rw [volume_real_ball_eq 0 hR_pos]
      exact mul_pos (unitBallVol_pos n) (pow_pos hR_pos n)
    have hpos_num : 0 < volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) := by
      have h0 : 0 < (1 - η) * δ := mul_pos (by linarith) hδ_pos
      exact (lt_div_iff₀ hvolR).mp (lt_trans h0 hR_dens) |>.trans_le' (by positivity)
    linarith
  -- Cube index map `idxOf x i = ⌊x i / S⌋`:
  let idxOf : Euc n → (Fin n → ℤ) := fun x i => ⌊x i / S⌋
  let K : Finset (Fin n → ℤ) := F.image idxOf
  have hK_ne : K.Nonempty := hF_nonempty.image idxOf
  let Q : (Fin n → ℤ) → Set (Euc n) := fun k =>
    {y : Euc n | ∀ i : Fin n, S * (k i : ℝ) ≤ y i ∧ y i < S * (k i : ℝ) + S}
  have hx_mem_Q : ∀ x : Euc n, x ∈ Q (idxOf x) := fun x i => by
    have hfl := Int.floor_le (x i / S)
    have hlt := Int.lt_floor_add_one (x i / S)
    constructor
    · exact (le_div_iff₀ hS_pos).mp hfl |> fun h => by linarith
    · have := (div_lt_iff₀ hS_pos).mp hlt
      linarith
  have hQ_disj : Set.PairwiseDisjoint (K : Set (Fin n → ℤ)) Q := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne; ext i
    have h1 := hy₁ i; have h2 := hy₂ i
    have hlt1 : S * (k₁ i : ℝ) < S * ((k₂ i : ℝ) + 1) := by linarith
    have hlt2 : S * (k₂ i : ℝ) < S * ((k₁ i : ℝ) + 1) := by linarith
    have hi1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := lt_of_mul_lt_mul_left hlt1 hS_pos.le
    have hi2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := lt_of_mul_lt_mul_left hlt2 hS_pos.le
    have hz1 : k₁ i < k₂ i + 1 := by exact_mod_cast hi1
    have hz2 : k₂ i < k₁ i + 1 := by exact_mod_cast hi2
    omega
  have hQ_sub : (⋃ k ∈ K, Q k) ⊆ Metric.ball (0 : Euc n) (R + C_shift) := by
    intro y hy
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right] at hy ⊢
    rcases hy with ⟨k, hkK, hyQ⟩
    rcases Finset.mem_image.mp hkK with ⟨x, hxF, rfl⟩
    have hxQ := hx_mem_Q x
    have hcoord : ∀ i : Fin n, |y i - x i| ≤ S := fun i => by
      have h1 := hyQ i; have h2 := hxQ i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdist := norm_sub_le_mul_sqrt_of_coord_le hS_pos.le hcoord
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    have hxR : ‖x‖ < R + r / 2 := (hF_sub x hxF).2
    dsimp only [C_shift]
    linarith
  have hK_vol : (K.card : ℝ) * S ^ n ≤ unitBallVol n * (R + C_shift) ^ n := by
    have h1 : volume.real (⋃ k ∈ K, Q k) = (K.card : ℝ) * S ^ n := by
      rw [MeasureTheory.measureReal_biUnion_finset hQ_disj
        (fun k _ => cube_measurableSet (fun i => S * (k i : ℝ)) S)
        (fun k _ => by
          have hbdd : Q k ⊆ Metric.ball (0 : Euc n) (R + C_shift) :=
            (Set.subset_biUnion_of_mem (u := Q) (Finset.mem_coe.mpr ‹k ∈ K›)).trans hQ_sub
          exact (lt_of_le_of_lt (measure_mono hbdd) Metric.isBounded_ball.measure_lt_top).ne)]
      simp only [Q, volume_real_cube (S := S) _ hS_pos.le, Finset.sum_const, nsmul_eq_mul]
    rw [← h1, ← volume_real_ball_eq (0 : Euc n) (by linarith : 0 < R + C_shift)]
    exact MeasureTheory.measureReal_mono hQ_sub Metric.isBounded_ball.measure_lt_top.ne
  -- Pigeonhole over cubes `k ∈ K`: choose `k₀` maximizing `#(F.filter (idxOf · = k))`!
  rcases Finset.exists_max_image K (fun k => (F.filter (fun x => idxOf x = k)).card) hK_ne with
    ⟨k₀, hk₀K, hk₀_max⟩
  let T_pts : Finset (Euc n) := F.filter (fun x => idxOf x = k₀)
  have hT_ne : T_pts.Nonempty := by
    rcases Finset.mem_image.mp hk₀K with ⟨x, hxF, hx_idx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxF, hx_idx⟩⟩
  have hF_le_KT : (F.card : ℝ) ≤ (K.card : ℝ) * (T_pts.card : ℝ) := by
    have hpart : F.card = ∑ k ∈ K, (F.filter (fun x => idxOf x = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, K, Finset.mem_image]
        exact ⟨fun hx => ⟨idxOf x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hnat : F.card ≤ K.card * T_pts.card := by
      rw [hpart]
      calc ∑ k ∈ K, (F.filter (fun x => idxOf x = k)).card
          ≤ ∑ _ ∈ K, T_pts.card := Finset.sum_le_sum fun k hk => hk₀_max k hk
        _ = K.card * T_pts.card := by simp
    exact_mod_cast hnat
  -- Verify `r`-separation modulo `scaleLattice (S + r) (stdLattice n)`!
  have hsep : ∀ v ∈ scaleLattice (S + r) (stdLattice n), ∀ x ∈ T_pts, ∀ y ∈ T_pts,
      (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖ := by
    intro v hv x hx y hy hdisj
    by_cases hv0 : v = 0
    · subst hv0
      rcases hdisj with h | hxy
      · exact absurd rfl h
      · simpa using hX.2 x (hF_sub x (Finset.mem_filter.mp hx).1).1 y
          (hF_sub y (Finset.mem_filter.mp hy).1).1 hxy
    · have hvinv : (S + r)⁻¹ • v ∈ stdLattice n :=
        (mem_scaleLattice_iff (show S + r ≠ 0 by linarith) v).mp hv
      have hcoord_ne : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (by ext i; exact hall i)
      rcases hcoord_ne with ⟨i, hi⟩
      rcases (mem_stdLattice_iff _).mp hvinv i with ⟨m, hm⟩
      have hm0 : m ≠ 0 := by
        intro h0; apply hi
        have h1 : (S + r)⁻¹ * v i = 0 := by simpa [h0] using hm
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (by linarith))
      have hvi_eq : v i = (S + r) * (m : ℝ) := by
        have h1 : (S + r)⁻¹ * v i = (m : ℝ) := hm
        have := congrArg ((S + r) * ·) h1
        rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at this
      have hvi_abs : S + r ≤ |v i| := by
        rw [hvi_eq, abs_mul, abs_of_pos (by linarith : 0 < S + r), ← Int.cast_abs]
        have hm1 : (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hm0
        nlinarith [hS_pos, hr]
      have hxQ := hx_mem_Q x i
      have hyQ := hx_mem_Q y i
      rw [(Finset.mem_filter.mp hx).2] at hxQ
      rw [(Finset.mem_filter.mp hy).2] at hyQ
      have hxy_abs : |x i - y i| ≤ S := abs_le.mpr ⟨by linarith, by linarith⟩
      have htri : |v i| - |x i - y i| ≤ |v i + (x i - y i)| := by
        have h1 := abs_add_le (v i + (x i - y i)) (-(x i - y i))
        rw [show v i + (x i - y i) + -(x i - y i) = v i by ring, abs_neg] at h1
        linarith
      have hnorm_ge : |(v + x - y) i| ≤ ‖v + x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v + x - y) i
      have hcomp : (v + x - y) i = v i + (x i - y i) := by simp; ring
      rw [hcomp] at hnorm_ge
      linarith
  -- Combine the volume inequalities!
  refine ⟨S, T_pts, hS_pos, hT_ne, hsep, ?_⟩
  have hvolR : volume.real (Metric.ball (0 : Euc n) R) = unitBallVol n * R ^ n :=
    volume_real_ball_eq 0 hR_pos
  have hVn : 0 < unitBallVol n := unitBallVol_pos n
  have hvolR_pos : 0 < volume.real (Metric.ball (0 : Euc n) R) := by rw [hvolR]; positivity
  have h1 : (1 - η) * δ * (unitBallVol n * R ^ n) ≤ (F.card : ℝ) * (unitBallVol n * (r / 2) ^ n) := by
    have := (lt_div_iff₀ hvolR_pos).mp hR_dens
    rw [hvolR] at this
    exact this.le.trans hvol_le_F
  have h2 : (1 - η) * δ * R ^ n ≤ (K.card : ℝ) * (T_pts.card : ℝ) * (r / 2) ^ n := by
    have hmul : (1 - η) * δ * (unitBallVol n * R ^ n) ≤
        ((K.card : ℝ) * (T_pts.card : ℝ)) * (unitBallVol n * (r / 2) ^ n) :=
      h1.trans (mul_le_mul_of_nonneg_right hF_le_KT (by positivity))
    have hrew1 : (1 - η) * δ * (unitBallVol n * R ^ n) = unitBallVol n * ((1 - η) * δ * R ^ n) := by ring
    have hrew2 : (K.card : ℝ) * (T_pts.card : ℝ) * (unitBallVol n * (r / 2) ^ n) =
        unitBallVol n * ((K.card : ℝ) * (T_pts.card : ℝ) * (r / 2) ^ n) := by ring
    rw [hrew1, hrew2] at hmul
    exact le_of_mul_le_mul_left hmul hVn
  have hK_le : (K.card : ℝ) ≤ unitBallVol n * (R + C_shift) ^ n / S ^ n :=
    (le_div_iff₀ (pow_pos hS_pos n)).mpr hK_vol
  have h3 : (1 - η) * δ * R ^ n ≤
      (unitBallVol n * (R + C_shift) ^ n / S ^ n) * (T_pts.card : ℝ) * (r / 2) ^ n := by
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right hK_le (mul_nonneg (Nat.cast_nonneg T_pts.card) (pow_nonneg (half_pos hr).le n))
    linarith
  have h4 : (1 - η) * δ * (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n ≤
      (T_pts.card : ℝ) * unitBallVol n * (r / 2) ^ n / (S + r) ^ n := by
    have hpos_den : 0 < (R + C_shift) ^ n * (S + r) ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_right h3 (show 0 ≤ S ^ n / ((R + C_shift) ^ n * (S + r) ^ n) by positivity)
    have hLHS : (1 - η) * δ * R ^ n * (S ^ n / ((R + C_shift) ^ n * (S + r) ^ n)) =
        (1 - η) * δ * (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n := by
      rw [div_pow, div_pow]; field_simp [hR_pos.ne', (show R + C_shift ≠ 0 by linarith), hS_pos.ne', (show S + r ≠ 0 by linarith)]
    have hRHS : unitBallVol n * (R + C_shift) ^ n / S ^ n * (T_pts.card : ℝ) * (r / 2) ^ n *
        (S ^ n / ((R + C_shift) ^ n * (S + r) ^ n)) =
        (T_pts.card : ℝ) * unitBallVol n * (r / 2) ^ n / (S + r) ^ n := by
      field_simp [(show R + C_shift ≠ 0 by linarith), hS_pos.ne', (show S + r ≠ 0 by linarith)]
    rw [hLHS, hRHS] at hmul
    exact hmul
  have h5 : (1 - η) ^ 3 * δ ≤ (1 - η) * δ * (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n := by
    have hnn1 : 0 ≤ (1 - η) * δ := mul_nonneg (by linarith) hδ_pos.le
    have hprod : (1 - η) ^ 2 ≤ (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n := by
      rw [sq]; exact mul_le_mul hR_ratio.le hS_ratio.le (by linarith) (by positivity)
    calc (1 - η) ^ 3 * δ = ((1 - η) * δ) * (1 - η) ^ 2 := by ring
      _ ≤ ((1 - η) * δ) * ((R / (R + C_shift)) ^ n * (S / (S + r)) ^ n) :=
          mul_le_mul_of_nonneg_left hprod hnn1
      _ = (1 - η) * δ * (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n := by ring
  exact (mul_le_mul_of_nonneg_right hη3 hδ_pos.le).trans (h5.trans h4)

/-- Every `n ≥ 1` has `DeltaPacking n ≤ 1`. -/
lemma deltaPacking_le_one (n : ℕ) : DeltaPacking n ≤ 1 := by
  unfold DeltaPacking
  by_cases hne : ({δ : ℝ | ∃ (r : ℝ) (X : Set (Euc n)), IsPacking r X ∧ δ = packingUpperDensity r X}).Nonempty
  · refine csSup_le hne ?_
    rintro δ ⟨r, X, _, rfl⟩
    exact packingUpperDensity_le_one r X
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- **Greedy saturated periodic packing lower bound**: for every `n ≥ 1`, `(1 / 3)^n ≤ DeltaPacking n`.
Obtained by taking a maximum-cardinality `1`-separated subset `T_pts ⊆ [0, 2)^n` and repeating it
with lattice `3 ℤ^n`. -/
theorem deltaPacking_ge_inv_three_pow {n : ℕ} (hn : 1 ≤ n) :
    (1 / 3 : ℝ) ^ n ≤ DeltaPacking n := by
  let Q₀ : Set (Euc n) := {y : Euc n | ∀ i : Fin n, (0 : ℝ) ≤ y i ∧ y i < 2}
  let IsGood (T : Finset (Euc n)) : Prop :=
    (∀ x ∈ T, x ∈ Q₀) ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 : ℝ) ≤ ‖x - y‖
  have hVn : 0 < unitBallVol n := unitBallVol_pos n
  -- Every good `T` has `(#T) * V_n * (1/2)^n ≤ volume.real (B(0, 2√n + 1))`!
  let R_box : ℝ := 2 * Real.sqrt (n : ℝ) + 1
  have hR_box : 0 < R_box := by dsimp only [R_box]; positivity
  let M_cap : ℕ := Nat.floor (volume.real (Metric.ball (0 : Euc n) R_box) / (unitBallVol n * (1 / 2 : ℝ) ^ n)) + 1
  have hcard_le : ∀ T : Finset (Euc n), IsGood T → T.card ≤ M_cap := by
    intro T hT
    have hdisj : Set.PairwiseDisjoint (T : Set (Euc n)) (fun x => Metric.ball x (1 / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      have hdist := hT.2 x hx y hy hxy
      have h1 : ‖x - z‖ < 1 / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzx
      have h2 : ‖z - y‖ < 1 / 2 := by simpa [dist_eq_norm] using hzy
      have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
      linarith
    have hsub : (⋃ x ∈ T, Metric.ball x (1 / 2)) ⊆ Metric.ball (0 : Euc n) R_box := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
      rcases hz with ⟨x, hxT, hzx⟩
      have hx_norm : ‖x‖ ≤ 2 * Real.sqrt (n : ℝ) := by
        have hcoord : ∀ i : Fin n, |x i - (0 : Euc n) i| ≤ 2 := fun i => by
          have h := hT.1 x hxT i
          simp only [PiLp.zero_apply, sub_zero]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        simpa using norm_sub_le_mul_sqrt_of_coord_le (by norm_num : (0 : ℝ) ≤ 2) hcoord
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
      dsimp only [R_box]; linarith
    have hvol : (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) ≤
        volume.real (Metric.ball (0 : Euc n) R_box) := by
      have h1 : volume.real (⋃ x ∈ T, Metric.ball x (1 / 2)) =
          (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) := by
        rw [MeasureTheory.measureReal_biUnion_finset hdisj
          (fun _ _ => Metric.isOpen_ball.measurableSet)
          (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)]
        simp only [volume_real_ball_eq _ (by norm_num : (0 : ℝ) < 1 / 2), Finset.sum_const, nsmul_eq_mul]
      rw [← h1]
      exact MeasureTheory.measureReal_mono hsub Metric.isBounded_ball.measure_lt_top.ne
    have hlt : (T.card : ℝ) < (M_cap : ℝ) := by
      have hdiv := (le_div_iff₀ (show 0 < unitBallVol n * (1 / 2 : ℝ) ^ n by positivity)).mpr hvol
      have hfl : volume.real (Metric.ball (0 : Euc n) R_box) / (unitBallVol n * (1 / 2 : ℝ) ^ n) < (M_cap : ℝ) := by
        dsimp only [M_cap]; exact_mod_cast Nat.lt_floor_add_one _
      linarith
    exact (Nat.cast_lt.mp hlt).le
  -- Pick maximum cardinality `k_max ≤ M_cap` with `∃ T, IsGood T ∧ T.card = k_max`!
  classical
  let P_card (k : ℕ) : Prop := ∃ T : Finset (Euc n), IsGood T ∧ T.card = k
  have hP0 : P_card 0 := ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  let k_max : ℕ := Nat.findGreatest P_card M_cap
  have hP_max : P_card k_max := Nat.findGreatest_spec (Nat.zero_le M_cap) hP0
  rcases hP_max with ⟨T, hT_good, hT_card⟩
  -- Maximality implies `Q₀ ⊆ ⋃ x ∈ T, Metric.ball x 1`!
  have hcov_Q0 : Q₀ ⊆ ⋃ x ∈ T, Metric.ball x 1 := by
    intro y hy
    by_contra hnot
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, not_exists, not_lt] at hnot
    have hy_notT : y ∉ T := fun hyT => by
      have := hnot y hyT; simp at this; linarith
    have hT' : IsGood (insert y T) := by
      refine ⟨fun x hx => ?_, fun x hx z hz hxz => ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hy
        · exact hT_good.1 x hxT
      · rcases Finset.mem_insert.mp hx with rfl | hxT <;> rcases Finset.mem_insert.mp hz with rfl | hzT
        · exact absurd rfl hxz
        · exact hnot z hzT
        · rw [norm_sub_rev]; exact hnot x hxT
        · exact hT_good.2 x hxT z hzT hxz
    have hcard' : (insert y T).card = k_max + 1 := by
      rw [Finset.card_insert_of_notMem hy_notT, hT_card]
    have hle_cap : k_max + 1 ≤ M_cap := hcard' ▸ hcard_le (insert y T) hT'
    have hgt : k_max + 1 ≤ k_max := Nat.le_findGreatest hle_cap ⟨insert y T, hT', hcard'⟩
    omega
  have hT_vol : (2 : ℝ) ^ n ≤ (T.card : ℝ) * unitBallVol n := by
    have hQ0_vol : volume.real Q₀ = (2 : ℝ) ^ n := by
      simpa [Q₀] using volume_real_cube (n := n) (fun _ => (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
    have hU_le : volume.real (⋃ x ∈ T, Metric.ball x 1) ≤ (T.card : ℝ) * unitBallVol n := by
      calc volume.real (⋃ x ∈ T, Metric.ball x 1)
          ≤ ∑ x ∈ T, volume.real (Metric.ball x 1) :=
            MeasureTheory.measureReal_biUnion_finset_le T (fun x => Metric.ball x 1)
        _ = (T.card : ℝ) * unitBallVol n := by
            simp only [volume_real_ball_eq _ zero_lt_one, one_pow, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [← hQ0_vol]
    exact (MeasureTheory.measureReal_mono hcov_Q0
      ((lt_of_le_of_lt (measure_biUnion_finset_le T _)
        (ENNReal.sum_lt_top.mpr fun _ _ => Metric.isBounded_ball.measure_lt_top)).ne)).trans hU_le
  -- Periodize `T` on lattice `3 ℤ^n`: `X = {3 k + c | k : Fin n → ℤ, c ∈ T}`!
  let X : Set (Euc n) := {z : Euc n | ∃ (k : Fin n → ℤ) (c : Euc n), c ∈ T ∧ z = (3 : ℝ) • intVec k + c}
  have hX_pack : IsPacking 1 X := by
    refine ⟨one_pos, fun x hx y hy hxy => ?_⟩
    rcases hx with ⟨kx, cx, hcx, rfl⟩
    rcases hy with ⟨ky, cy, hcy, rfl⟩
    by_cases hk : kx = ky
    · subst hk
      have hne : cx ≠ cy := fun h => hxy (by rw [h])
      simpa [add_sub_add_left_eq_sub] using hT_good.2 cx hcx cy hcy hne
    · have hne_i : ∃ i : Fin n, kx i ≠ ky i := by
        by_contra hall; push Not at hall; exact hk (funext hall)
      rcases hne_i with ⟨i, hi⟩
      have hdiff_ge : (3 : ℝ) ≤ |(3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)| := by
        have h1 : (3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ) = 3 * ((kx i - ky i : ℤ) : ℝ) := by
          push_cast; ring
        rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), ← Int.cast_abs]
        have hge1 : (1 : ℝ) ≤ ((|kx i - ky i| : ℤ) : ℝ) := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
        linarith
      have hcxQ := hT_good.1 cx hcx i
      have hcyQ := hT_good.1 cy hcy i
      have hc_le : |cx i - cy i| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hnorm_ge : |(((3 : ℝ) • intVec kx + cx) - ((3 : ℝ) • intVec ky + cy)) i| ≤
          ‖((3 : ℝ) • intVec kx + cx) - ((3 : ℝ) • intVec ky + cy)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (((3 : ℝ) • intVec kx + cx) - ((3 : ℝ) • intVec ky + cy)) i
      have hcomp : (((3 : ℝ) • intVec kx + cx) - ((3 : ℝ) • intVec ky + cy)) i =
          ((3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)) + (cx i - cy i) := by
        simp [intVec]; ring
      rw [hcomp] at hnorm_ge
      have htri : |(3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)| - |cx i - cy i| ≤
          |((3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)) + (cx i - cy i)| := by
        have h1 := abs_add_le (((3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)) + (cx i - cy i)) (-(cx i - cy i))
        rw [show ((3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)) + (cx i - cy i) + -(cx i - cy i) =
          (3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ) by ring, abs_neg] at h1
        linarith
      linarith
  -- Lower bound `packingUpperDensity 1 X ≥ (T.card * V_n * (1/2)^n) / 3^n ≥ (1/3)^n`!
  have hX_dens : (1 / 3 : ℝ) ^ n ≤ packingUpperDensity 1 X := by
    let C_in : ℝ := 3 * Real.sqrt (n : ℝ) + 1
    have hC_in : 0 < C_in := by dsimp only [C_in]; positivity
    have hR_lb : ∀ R : ℝ, C_in < R →
        ((R - C_in) / R) ^ n * ((1 / 3 : ℝ) ^ n) ≤
          volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) /
            volume.real (Metric.ball (0 : Euc n) R) := by
      intro R hR
      have hR_pos : 0 < R := lt_trans hC_in hR
      let K_R : Set (Fin n → ℤ) := {k : Fin n → ℤ | ∃ y ∈ Metric.ball (0 : Euc n) (R - C_in),
        ∀ i : Fin n, (3 : ℝ) * (k i : ℝ) ≤ y i ∧ y i < (3 : ℝ) * (k i : ℝ) + 3}
      have hKR_fin : K_R.Finite := by
        -- Each `k ∈ K_R` has `|3 k_i| ≤ R + 3`, finitely many integer tuples!
        let M : ℤ := ⌈R / 3⌉ + 2
        refine (Set.Finite.pi fun _ : Fin n => Set.finite_Icc (-M) M).subset fun k hk => ?_
        rcases hk with ⟨y, hyB, hyQ⟩
        intro i _
        have hy_norm : |y i| ≤ R := by
          have h1 : ‖y‖ < R - C_in := by simpa [Metric.mem_ball, dist_zero_right] using hyB
          have h2 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
          linarith
        have hki := hyQ i
        have hM_ge : R / 3 + 2 ≤ (M : ℝ) := by
          dsimp only [M]; push_cast; linarith [Int.le_ceil (R / 3)]
        have hlo : (-M : ℝ) ≤ (k i : ℝ) := by linarith [(abs_le.mp hy_norm).1]
        have hhi : (k i : ℝ) ≤ (M : ℝ) := by linarith [(abs_le.mp hy_norm).2]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      let Kfin : Finset (Fin n → ℤ) := hKR_fin.toFinset
      let Q3 : (Fin n → ℤ) → Set (Euc n) := fun k =>
        {y : Euc n | ∀ i : Fin n, (3 : ℝ) * (k i : ℝ) ≤ y i ∧ y i < (3 : ℝ) * (k i : ℝ) + 3}
      have hball_cov : Metric.ball (0 : Euc n) (R - C_in) ⊆ ⋃ k ∈ Kfin, Q3 k := by
        intro y hy
        simp only [Set.mem_iUnion]
        let k : Fin n → ℤ := fun i => ⌊y i / 3⌋
        have hyQ : y ∈ Q3 k := fun i => by
          have h1 := Int.floor_le (y i / 3)
          have h2 := Int.lt_floor_add_one (y i / 3)
          exact ⟨by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp h1],
                 by linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp h2]⟩
        exact ⟨k, hKR_fin.mem_toFinset.mpr ⟨y, hy, hyQ⟩, hyQ⟩
      have hKR_card : unitBallVol n * (R - C_in) ^ n ≤ (Kfin.card : ℝ) * (3 : ℝ) ^ n := by
        rw [← volume_real_ball_eq (0 : Euc n) (by linarith : 0 < R - C_in)]
        calc volume.real (Metric.ball (0 : Euc n) (R - C_in))
            ≤ volume.real (⋃ k ∈ Kfin, Q3 k) :=
              MeasureTheory.measureReal_mono hball_cov
                ((lt_of_le_of_lt (measure_biUnion_finset_le Kfin Q3)
                  (ENNReal.sum_lt_top.mpr fun k hk => by
                    have hbdd : Q3 k ⊆ Metric.ball (0 : Euc n) (R + 3 * Real.sqrt (n : ℝ)) := by
                      intro z hz
                      rcases hKR_fin.mem_toFinset.mp hk with ⟨y, hyB, hyQ⟩
                      have hcoord : ∀ i, |z i - y i| ≤ 3 := fun i =>
                        abs_le.mpr ⟨by linarith [hz i, hyQ i], by linarith [hz i, hyQ i]⟩
                      have hdist := norm_sub_le_mul_sqrt_of_coord_le (by norm_num : (0 : ℝ) ≤ 3) hcoord
                      have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (z - y) y
                      have hyR : ‖y‖ < R - C_in := by simpa [Metric.mem_ball, dist_zero_right] using hyB
                      rw [Metric.mem_ball, dist_zero_right]; linarith
                    exact lt_of_le_of_lt (measure_mono hbdd) Metric.isBounded_ball.measure_lt_top)).ne)
          _ ≤ ∑ k ∈ Kfin, volume.real (Q3 k) := MeasureTheory.measureReal_biUnion_finset_le Kfin Q3
          _ = (Kfin.card : ℝ) * (3 : ℝ) ^ n := by
              simp only [Q3, volume_real_cube (S := 3) _ (by norm_num : (0 : ℝ) ≤ 3), Finset.sum_const, nsmul_eq_mul]
      -- Every ball `B(3 k + c, 1/2)` for `k ∈ Kfin, c ∈ T` lies inside `B(0, R) ∩ ⋃_{x ∈ X} B(x, 1/2)`!
      let Pts : Finset (Euc n) := (Kfin ×ˢ T).image (fun p => (3 : ℝ) • intVec p.1 + p.2)
      have hinj : Set.InjOn (fun p : (Fin n → ℤ) × Euc n => (3 : ℝ) • intVec p.1 + p.2)
          ((Kfin ×ˢ T : Finset _) : Set _) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hc₁ := hT_good.1 p₁.2 (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2
        have hc₂ := hT_good.1 p₂.2 (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2
        have hk : p₁.1 = p₂.1 := by
          ext i
          have hi : (3 : ℝ) * (p₁.1 i : ℝ) + p₁.2 i = (3 : ℝ) * (p₂.1 i : ℝ) + p₂.2 i := by
            have := congrArg (fun v : Euc n => v i) heq
            simpa [intVec] using this
          have h1 := hc₁ i; have h2 := hc₂ i
          have hlt1 : (p₁.1 i : ℝ) < (p₂.1 i : ℝ) + 1 := by linarith
          have hlt2 : (p₂.1 i : ℝ) < (p₁.1 i : ℝ) + 1 := by linarith
          have hz1 : p₁.1 i < p₂.1 i + 1 := by exact_mod_cast hlt1
          have hz2 : p₂.1 i < p₁.1 i + 1 := by exact_mod_cast hlt2
          omega
        have hc : p₁.2 = p₂.2 := by
          dsimp only at heq; rw [hk] at heq; exact add_left_cancel heq
        exact Prod.ext hk hc
      have hPts_card : Pts.card = Kfin.card * T.card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product]
      have hPts_sub_X : ∀ x ∈ Pts, x ∈ X := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨⟨k, c⟩, hkc, rfl⟩
        exact ⟨k, c, (Finset.mem_product.mp hkc).2, rfl⟩
      have hPts_balls_sub : (⋃ x ∈ Pts, Metric.ball x (1 / 2)) ⊆
          Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2) := by
        intro z hz
        simp only [Set.mem_iUnion] at hz
        rcases hz with ⟨x, hxPts, hzx⟩
        refine ⟨?_, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hPts_sub_X x hxPts, hzx⟩⟩⟩
        rcases Finset.mem_image.mp hxPts with ⟨⟨k, c⟩, hkc, rfl⟩
        rcases hKR_fin.mem_toFinset.mp (Finset.mem_product.mp hkc).1 with ⟨y, hyB, hyQ⟩
        have hcQ := hT_good.1 c (Finset.mem_product.mp hkc).2
        have hcoord : ∀ i : Fin n, |((3 : ℝ) • intVec k + c) i - y i| ≤ 3 := fun i => by
          have h1 := hyQ i; have h2 := hcQ i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hdist := norm_sub_le_mul_sqrt_of_coord_le (by norm_num : (0 : ℝ) ≤ 3) hcoord
        have hzx_n : ‖z - ((3 : ℝ) • intVec k + c)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hzx
        have hy_n : ‖y‖ < R - C_in := by simpa [Metric.mem_ball, dist_zero_right] using hyB
        have htri1 : ‖z‖ ≤ ‖z - ((3 : ℝ) • intVec k + c)‖ + ‖(3 : ℝ) • intVec k + c‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - ((3 : ℝ) • intVec k + c)) ((3 : ℝ) • intVec k + c)
        have htri2 : ‖(3 : ℝ) • intVec k + c‖ ≤ ‖((3 : ℝ) • intVec k + c) - y‖ + ‖y‖ := by
          simpa [sub_add_cancel] using norm_add_le (((3 : ℝ) • intVec k + c) - y) y
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [C_in] at hy_n; linarith
      have hPts_disj : Set.PairwiseDisjoint (Pts : Set (Euc n)) (fun x => Metric.ball x (1 / 2)) := by
        intro x hx y hy hxy
        rw [Function.onFun, Set.disjoint_left]
        intro z hzx hzy
        have hdist := hX_pack.2 x (hPts_sub_X x hx) y (hPts_sub_X y hy) hxy
        have h1 : ‖x - z‖ < 1 / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzx
        have h2 : ‖z - y‖ < 1 / 2 := by simpa [dist_eq_norm] using hzy
        have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
        linarith
      have hvol_Pts : (Kfin.card : ℝ) * (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) ≤
          volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) := by
        have h1 : volume.real (⋃ x ∈ Pts, Metric.ball x (1 / 2)) =
            (Kfin.card : ℝ) * (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) := by
          rw [MeasureTheory.measureReal_biUnion_finset hPts_disj
            (fun _ _ => Metric.isOpen_ball.measurableSet)
            (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)]
          simp only [volume_real_ball_eq _ (by norm_num : (0 : ℝ) < 1 / 2), Finset.sum_const, nsmul_eq_mul,
            hPts_card, Nat.cast_mul]
        rw [← h1]
        exact MeasureTheory.measureReal_mono hPts_balls_sub
          ((lt_of_le_of_lt (measure_mono Set.inter_subset_left) Metric.isBounded_ball.measure_lt_top).ne)
      rw [volume_real_ball_eq (0 : Euc n) hR_pos, le_div_iff₀ (mul_pos hVn (pow_pos hR_pos n))]
      have hprod : ((R - C_in) / R) ^ n * (1 / 3 : ℝ) ^ n * (unitBallVol n * R ^ n) =
          (unitBallVol n * (R - C_in) ^ n / 3 ^ n) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by
        rw [div_pow, div_pow, one_pow, show (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 by
          rw [← mul_pow]; norm_num]
        field_simp [hR_pos.ne']
      rw [hprod]
      have hK_ge : unitBallVol n * (R - C_in) ^ n / (3 : ℝ) ^ n ≤ (Kfin.card : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr hKR_card
      calc (unitBallVol n * (R - C_in) ^ n / 3 ^ n) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)
          ≤ (Kfin.card : ℝ) * (((T.card : ℝ) * unitBallVol n) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul hK_ge (mul_le_mul_of_nonneg_right hT_vol (by positivity)) (by positivity) (Nat.cast_nonneg _)
        _ = (Kfin.card : ℝ) * (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) := by ring
        _ ≤ volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) := hvol_Pts
    -- Let `R → ∞`: `((R - C_in) / R)^n * (1/3)^n → (1/3)^n`!
    have hlim : Tendsto (fun R : ℝ => ((R - C_in) / R) ^ n * (1 / 3 : ℝ) ^ n) atTop (𝓝 ((1 / 3 : ℝ) ^ n)) := by
      have h1 : Tendsto (fun R : ℝ => 1 - C_in / R) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h1
      have h2 : Tendsto (fun R : ℝ => ((R - C_in) / R) ^ n) atTop (𝓝 1) := by
        rw [← one_pow n]
        refine (h1.pow n).congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        congr 1; field_simp [hR.ne']
      simpa using h2.mul tendsto_const_nhds
    unfold packingUpperDensity
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun R : ℝ =>
        volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) /
          volume.real (Metric.ball (0 : Euc n) R)) := by
      refine ⟨1, Filter.eventually_map.mpr ?_⟩
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hvol_pos : 0 < volume.real (Metric.ball (0 : Euc n) R) := by
        rw [volume_real_ball_eq 0 hR]; exact mul_pos hVn (pow_pos hR n)
      rw [div_le_one hvol_pos]
      exact MeasureTheory.measureReal_mono Set.inter_subset_left Metric.isBounded_ball.measure_lt_top.ne
    have hlim_le : limsup (fun R : ℝ => ((R - C_in) / R) ^ n * (1 / 3 : ℝ) ^ n) atTop ≤
        limsup (fun R : ℝ =>
          volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) /
            volume.real (Metric.ball (0 : Euc n) R)) atTop :=
      Filter.limsup_le_limsup (by filter_upwards [Filter.eventually_gt_atTop C_in] with R hR; exact hR_lb R hR)
        hlim.isCoboundedUnder_le
        hbdd
    rw [hlim.limsup_eq] at hlim_le
    exact hlim_le
  refine hX_dens.trans (le_csSup ⟨1, ?_⟩ ⟨1, X, hX_pack, rfl⟩)
  rintro _ ⟨r, Y, _, rfl⟩
  exact packingUpperDensity_le_one r Y

/-- Auxiliary: `(2 : ℝ) ^ (2 / (n : ℝ)) → 1` as `n → ∞`. -/
lemma tendsto_two_rpow_two_div_nat :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (2 / (n : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.exp (Real.log 2 * (2 / (n : ℝ)))) atTop (𝓝 (Real.exp (Real.log 2 * 0))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul h0)
  simp only [mul_zero, Real.exp_zero] at h1
  refine h1.congr fun n => ?_
  rw [Real.rpow_def_of_pos two_pos]

end SpherePackingPW
