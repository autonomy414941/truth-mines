module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TruthMines.Core.Probability.StatMech.Loewner.ShortTime

/-!
# The mean of a function at the exit from a compact set

Let `Ω` be an open set in a finite-dimensional space, let `K ⊆ Ω` be compact, and let `b` be a
vector field of class `C¹` on `Ω`. Let `Z` solve

`Z_t = z + ∫₀ᵗ b (Z_s) ds + (B_t - B_0) v`

for a Brownian motion `B` and a point `z ∈ K`, up to the first time `σ` when `Z` leaves `K`, or up
to a given time `t` if this is earlier (`IsExit`, `exists_isExit`). If `F` is of class `C³` on `Ω`
and `L F = ∂_b F + ½ ∂_v ∂_v F ≤ c` on `K`, then

`E F (Z_σ) ≤ F z + c E σ`

(`IsExit.integral_le`). This is Dynkin's formula, for inequalities. The noise is additive, so the
proof needs no stochastic integral: it uses the short-time estimate of `ShortTime.lean` on a grid of
times, the independence of the increments of `B` from the past, and dominated convergence.

Reference: D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
Section VII.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ## Exit times on a grid -/

section ExitTime

variable {X : Type*} {K : Set X} {t : ℝ≥0} {Z : ℝ → X}

/-- The exit time from `K`, or `t` if this is earlier. -/
noncomputable def exitTime (K : Set X) (t : ℝ≥0) (Z : ℝ → X) : ℝ≥0 :=
  sInf ({s : ℝ≥0 | Z s ∉ K} ∪ {t})

open Classical in
/-- The first time `k ≤ n` when a sequence is not in `K`, or `n` if there is no such time. -/
noncomputable def exitIndex (K : Set X) (Y : ℕ → X) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if ∀ i ≤ n, Y i ∈ K then n + 1 else exitIndex K Y n

theorem exitIndex_spec (K : Set X) (Y : ℕ → X) (n : ℕ) :
    exitIndex K Y n ≤ n ∧ (∀ i < exitIndex K Y n, Y i ∈ K) ∧
      (exitIndex K Y n < n → Y (exitIndex K Y n) ∉ K) := by
  induction n with
  | zero => simp [exitIndex]
  | succ n ih =>
    rw [exitIndex]
    split_ifs with h
    · exact ⟨le_rfl, fun i hi ↦ h i (Nat.lt_succ_iff.1 hi), fun hi ↦ absurd hi (lt_irrefl _)⟩
    · refine ⟨ih.1.trans n.le_succ, ih.2.1, fun _ hmem ↦ h fun i hi ↦ ?_⟩
      rcases ih.1.lt_or_eq with h1 | h1
      · exact absurd hmem (ih.2.2 h1)
      · rcases hi.lt_or_eq with h2 | h2
        · exact ih.2.1 i (h2.trans_eq h1.symm)
        · rwa [h2, ← h1]

theorem exitIndex_of_forall {Y : ℕ → X} {n : ℕ} (h : ∀ i < n, Y i ∈ K) : exitIndex K Y n = n := by
  cases n with
  | zero => rfl
  | succ n => rw [exitIndex, ite_eq_left fun i hi ↦ h i (Nat.lt_succ_iff.2 hi)]

theorem exitTime_le (K : Set X) (t : ℝ≥0) (Z : ℝ → X) : exitTime K t Z ≤ t :=
  csInf_le (OrderBot.bddBelow _) (Or.inr rfl)

theorem exitTime_le_of_notMem {s : ℝ≥0} (h : Z s ∉ K) : exitTime K t Z ≤ s :=
  csInf_le (OrderBot.bddBelow _) (Or.inl h)

variable [TopologicalSpace X]

theorem mem_of_le_exitTime (hK : IsClosed K) (hZ : ContinuousOn Z (Ici 0)) (h0 : Z 0 ∈ K)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ exitTime K t Z) : Z s ∈ K := by
  rcases hs0.eq_or_lt with rfl | hpos
  · exact h0
  have h1 : ContinuousWithinAt Z (Ico 0 s) s := (hZ s hs0).mono Ico_subset_Ici_self
  have h2 : s ∈ closure (Ico 0 s) := by
    rw [closure_Ico hpos.ne]
    exact ⟨hs0, le_rfl⟩
  refine hK.closure_subset_iff.2 ?_ (h1.mem_closure_image h2)
  rintro _ ⟨r, hr, rfl⟩
  lift r to ℝ≥0 using hr.1
  by_contra hr'
  exact absurd (NNReal.coe_le_coe.2 (exitTime_le_of_notMem (t := t) hr'))
    (not_le.2 (hr.2.trans_le hs))

theorem exitTime_eq_or_mem_frontier (hK : IsClosed K) (hZ : ContinuousOn Z (Ici 0))
    (h0 : Z 0 ∈ K) : exitTime K t Z = t ∨ Z (exitTime K t Z) ∈ frontier K := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  have hZ' : Continuous fun s : ℝ≥0 ↦ Z s := hZ.comp_continuous (by fun_prop) fun s ↦ s.2
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (mem_of_le_exitTime hK hZ h0 (NNReal.coe_nonneg _) le_rfl), ?_⟩
  have h1 : exitTime K t Z ∈ closure ({s : ℝ≥0 | Z s ∉ K} ∪ {t}) :=
    csInf_mem_closure ⟨t, Or.inr rfl⟩ (OrderBot.bddBelow _)
  rw [closure_union, closure_singleton] at h1
  rcases h1 with h1 | h1
  · exact map_mem_closure (f := fun s : ℝ≥0 ↦ Z s) hZ' h1 fun s hs ↦ hs
  · exact absurd h1 h

/-- On finer and finer grids, the exit times converge to the exit time. -/
theorem tendsto_exitIndex (hK : IsClosed K) (hZ : ContinuousOn Z (Ici 0)) :
    Tendsto (fun N : ℕ ↦ t / (N + 1 : ℕ) *
      (exitIndex K (fun i ↦ Z ((t / (N + 1 : ℕ) * i : ℝ≥0) : ℝ)) (N + 1) : ℝ≥0)) atTop
        (𝓝 (exitTime K t Z)) := by
  have hZ' : Continuous fun s : ℝ≥0 ↦ Z s := hZ.comp_continuous (by fun_prop) fun s ↦ s.2
  have hle (N : ℕ) (k : ℕ) (hk : k ≤ N + 1) : t / (N + 1 : ℕ) * (k : ℝ≥0) ≤ t := by
    calc t / (N + 1 : ℕ) * (k : ℝ≥0) ≤ t / (N + 1 : ℕ) * (N + 1 : ℕ) := by gcongr
      _ = t := div_mul_cancel₀ _ (by positivity)
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun N ↦ ha.trans_le ?_, fun a ha ↦ ?_⟩
  · -- the exit time on the grid is not earlier
    set Y : ℕ → X := fun i ↦ Z ((t / (N + 1 : ℕ) * i : ℝ≥0) : ℝ) with hY
    obtain ⟨h1, -, h3⟩ := exitIndex_spec K Y (N + 1)
    rcases h1.lt_or_eq with h | h
    · exact exitTime_le_of_notMem (h3 h)
    · rw [h]
      refine (exitTime_le K t Z).trans_eq ?_
      exact (div_mul_cancel₀ _ (by positivity)).symm
  · obtain ⟨s, hs, hsa⟩ := (csInf_lt_iff (OrderBot.bddBelow _) ⟨t, Or.inr rfl⟩).1 ha
    rcases le_or_gt t s with hts | hts
    · exact Eventually.of_forall fun N ↦
        ((hle N _ (exitIndex_spec K _ (N + 1)).1).trans hts).trans_lt hsa
    replace hs : Z s ∉ K := hs.resolve_right hts.ne
    have h1 : ∀ᶠ r : ℝ≥0 in 𝓝 s, Z r ∉ K ∧ r < a :=
      (hZ'.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds hs)).and (eventually_lt_nhds hsa)
    -- the grid points `h ⌈s / h⌉` converge to `s`
    have h2 : Tendsto (fun N : ℕ ↦ t / (N + 1 : ℕ)) atTop (𝓝 0) := by
      have h : Tendsto (fun N : ℕ ↦ t / (N : ℝ≥0)) atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simpa using tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)
      exact h.comp (tendsto_add_atTop_nat 1)
    have hpos (N : ℕ) : 0 < t / (N + 1 : ℕ) := div_pos (zero_le.trans_lt hts) (by positivity)
    have h3 : Tendsto (fun N : ℕ ↦ t / (N + 1 : ℕ) * (⌈s / (t / (N + 1 : ℕ))⌉₊ : ℝ≥0)) atTop
        (𝓝 s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add h2 : Tendsto (fun N : ℕ ↦ s + t / (N + 1 : ℕ))
          atTop (𝓝 s)) (fun N ↦ ?_) fun N ↦ ?_
      · rw [← div_le_iff₀' (hpos N)]
        exact Nat.le_ceil _
      · calc t / (N + 1 : ℕ) * (⌈s / (t / (N + 1 : ℕ))⌉₊ : ℝ≥0) ≤
            t / (N + 1 : ℕ) * (s / (t / (N + 1 : ℕ)) + 1) := by
              gcongr
              exact (Nat.ceil_lt_add_one zero_le).le
          _ = s + t / (N + 1 : ℕ) := by
              rw [mul_add, mul_one, mul_div_cancel₀ _ (hpos N).ne']
    filter_upwards [h3.eventually h1] with N hN
    refine lt_of_le_of_lt ?_ hN.2
    gcongr
    by_contra! hlt
    exact hN.1 ((exitIndex_spec K _ (N + 1)).2.1 _ hlt)

end ExitTime

/-! ## The estimate on a grid -/

section Grid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E} {F : E → ℝ} {v z : E}
  {K : Set E} {M c : ℝ} {Λ : ℝ≥0}

/-- The increments of Brownian motion after time `s` are independent of the past, so they may be
averaged first. -/
theorem integral_indicator_shiftPath_le {X : Type*} [TopologicalSpace X] (s : ℝ≥0)
    {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet A) (hAs : ∀ B, stopPath s B ∈ A ↔ B ∈ A)
    {y : C(ℝ≥0, ℝ) → X} (hy : Continuous y) (hys : ∀ B, y (stopPath s B) = y B)
    {φ : C(ℝ≥0, ℝ) × X → ℝ} (hφ : Continuous φ) {R : ℝ} (hR : ∀ p, ‖φ p‖ ≤ R) {g : X → ℝ}
    (hg : Continuous g) (hgR : ∀ x, ‖g x‖ ≤ R)
    (hle : ∀ B ∈ A, ∫ q, φ (q, y B) ∂wienerMeasure ≤ g (y B)) :
    ∫ B, A.indicator (fun B ↦ φ (shiftPath s B, y B)) B ∂wienerMeasure ≤
      ∫ B, A.indicator (fun B ↦ g (y B)) B ∂wienerMeasure := by
  let Φ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun p ↦ A.indicator (fun B ↦ φ (p.2, y B)) p.1
  let Ψ : C(ℝ≥0, ℝ) → ℝ := A.indicator fun B ↦ g (y B)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR (0, y 0))
  have hΦ : Measurable Φ := by
    have h1 : Φ = (Prod.fst ⁻¹' A).indicator fun p ↦ φ (p.2, y p.1) := by
      ext p
      by_cases hp : p.1 ∈ A <;> simp [Φ, hp]
    rw [h1]
    exact (hφ.comp (by fun_prop : Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
      (p.2, y p.1))).measurable.indicator (measurable_fst hA)
  have hΨ : Measurable Ψ := (hg.comp hy).measurable.indicator hA
  have hΦR (p) : ‖Φ p‖ ≤ R := (norm_indicator_le_norm_self _ _).trans (hR _)
  have hΨR (p) : ‖Ψ p‖ ≤ R := (norm_indicator_le_norm_self _ _).trans (hgR _)
  have hst := measurable_stopPath s
  have hsh := measurable_shiftPath s
  set P := wienerMeasure.map (stopPath s) with hP
  have : IsProbabilityMeasure P := by
    rw [hP, Measure.isProbabilityMeasure_map_iff hst.aemeasurable]
    infer_instance
  have hpair : wienerMeasure.map (fun B ↦ (stopPath s B, shiftPath s B)) =
      P.prod wienerMeasure := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hst.aemeasurable hsh.aemeasurable).1
      (indepFun_stopPath_shiftPath s), map_shiftPath_wienerMeasure]
  have h1 : ∫ B, A.indicator (fun B ↦ φ (shiftPath s B, y B)) B ∂wienerMeasure =
      ∫ p, Φ p ∂(P.prod wienerMeasure) := by
    rw [← hpair, integral_map (hst.prodMk hsh).aemeasurable hΦ.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun B ↦ ?_)
    by_cases hB : B ∈ A <;> simp [Φ, hB, hAs, hys]
  have h2 : ∫ B, A.indicator (fun B ↦ g (y B)) B ∂wienerMeasure = ∫ p, Ψ p ∂P := by
    rw [hP, integral_map hst.aemeasurable hΨ.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun B ↦ ?_)
    by_cases hB : B ∈ A <;> simp [Ψ, hB, hAs, hys]
  have hi : Integrable Φ (P.prod wienerMeasure) :=
    Integrable.of_bound hΦ.aestronglyMeasurable R (ae_of_all _ hΦR)
  rw [h1, h2, integral_prod _ hi]
  refine integral_mono hi.integral_prod_left
    (Integrable.of_bound hΨ.aestronglyMeasurable R (ae_of_all _ hΨR)) fun p ↦ ?_
  by_cases hp : p ∈ A
  · simpa [Φ, Ψ, hp] using hle p hp
  · simp [Φ, Ψ, hp]

theorem integral_exitIndex_le [CompleteSpace E] (hK : IsClosed K) (hb : LipschitzWith Λ b)
    (hM : ∀ x, ‖b x‖ ≤ M) (hF : ContDiff ℝ 3 F) (hFc : HasCompactSupport F)
    (hc : ∀ x ∈ K, noiseGenerator b v F x ≤ c) :
    ∃ C, 0 ≤ C ∧ ∀ (z : E) (h : ℝ≥0), h ≤ 1 → ∀ n : ℕ,
      ∫ B, (F (noiseFlow b (noise v B) z ((h * (exitIndex K (fun i ↦
          noiseFlow b (noise v B) z ((h * i : ℝ≥0) : ℝ)) n : ℝ≥0) : ℝ≥0) : ℝ)) -
        c * (h * (exitIndex K (fun i ↦
          noiseFlow b (noise v B) z ((h * i : ℝ≥0) : ℝ)) n : ℝ≥0) : ℝ≥0)) ∂wienerMeasure ≤
        F z + n * (C * (h * √(h : ℝ))) := by
  obtain ⟨C, hC, hshort⟩ := exists_integral_noiseFlow_le hb hM hF hFc v
  obtain ⟨R, hR⟩ := hFc.exists_bound_of_continuous hF.continuous
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  refine ⟨C, hC, fun z h hh n ↦ ?_⟩
  set Y : C(ℝ≥0, ℝ) → ℕ → E := fun B i ↦ noiseFlow b (noise v B) z ((h * i : ℝ≥0) : ℝ) with hY
  have hYc (i : ℕ) : Continuous fun B ↦ Y B i :=
    (continuous_noiseFlow hb hM v (h * i)).comp (by fun_prop : Continuous fun B : C(ℝ≥0, ℝ) ↦
      (B, z))
  let A : ℕ → Set C(ℝ≥0, ℝ) := fun n ↦ {B | ∀ i ≤ n, Y B i ∈ K}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (hK.preimage (hYc i)).measurableSet
  have hYs {i n : ℕ} (hi : i ≤ n) (B : C(ℝ≥0, ℝ)) : Y (stopPath (h * n) B) i = Y B i :=
    noiseFlow_stopPath hb hM v B z (by gcongr)
  let G : ℕ → C(ℝ≥0, ℝ) → ℝ := fun n B ↦
    F (Y B (exitIndex K (Y B) n)) - c * (h * (exitIndex K (Y B) n : ℝ≥0) : ℝ≥0)
  have hstep (n : ℕ) (B : C(ℝ≥0, ℝ)) : G (n + 1) B = G n B +
      ((A n).indicator (fun B ↦ F (Y B (n + 1))) B -
        (A n).indicator (fun B ↦ F (Y B n) + c * h) B) := by
    by_cases hB : B ∈ A n
    · have h1 : exitIndex K (Y B) n = n := exitIndex_of_forall fun i hi ↦ hB i hi.le
      have h2 : exitIndex K (Y B) (n + 1) = n + 1 :=
        exitIndex_of_forall fun i hi ↦ hB i (Nat.lt_succ_iff.1 hi)
      simp only [G, h1, h2, indicator_of_mem hB]
      push_cast
      ring
    · have h1 : exitIndex K (Y B) (n + 1) = exitIndex K (Y B) n := by
        rw [exitIndex]
        exact ite_eq_right hB
      simp only [G, h1, indicator_of_notMem hB]
      ring
  have hGi (n : ℕ) : Integrable (G n) wienerMeasure := by
    induction n with
    | zero =>
      have h1 : G 0 = fun B ↦ F (Y B 0) := by
        ext B
        simp [G, exitIndex]
      rw [h1]
      exact Integrable.of_bound (hF.continuous.comp (hYc 0)).aestronglyMeasurable R
        (ae_of_all _ fun B ↦ hR _)
    | succ n ih =>
      rw [show G (n + 1) = fun B ↦ _ from funext (hstep n)]
      refine ih.add (Integrable.sub ?_ ?_)
      · exact (Integrable.of_bound (hF.continuous.comp (hYc (n + 1))).aestronglyMeasurable R
          (ae_of_all _ fun B ↦ hR _)).indicator (hA n)
      · exact ((Integrable.of_bound (hF.continuous.comp (hYc n)).aestronglyMeasurable R
          (ae_of_all _ fun B ↦ hR _)).add (integrable_const _)).indicator (hA n)
  change ∫ B, G n B ∂wienerMeasure ≤ _
  induction n with
  | zero =>
    have h1 : G 0 = fun B ↦ F z := by
      ext B
      have h2 := (isNoiseSolution_noiseFlow hb hM (continuous_noise v B) 0 z).eq_add 0
        ⟨le_rfl, le_rfl⟩
      have h3 : noise v B 0 = 0 := by simpa using noise_coe v B 0
      rw [h3] at h2
      simp only [G, exitIndex, Y]
      simp [h2]
    rw [h1]
    simp
  | succ n ih =>
    have hi1 : Integrable ((A n).indicator fun B ↦ F (Y B (n + 1))) wienerMeasure :=
      (Integrable.of_bound (hF.continuous.comp (hYc (n + 1))).aestronglyMeasurable R
        (ae_of_all _ fun B ↦ hR _)).indicator (hA n)
    have hi2 : Integrable ((A n).indicator fun B ↦ F (Y B n) + c * h) wienerMeasure :=
      ((Integrable.of_bound (hF.continuous.comp (hYc n)).aestronglyMeasurable R
        (ae_of_all _ fun B ↦ hR _)).add (integrable_const _)).indicator (hA n)
    have hi3 : Integrable ((A n).indicator fun _ ↦ C * (h * √(h : ℝ))) wienerMeasure :=
      (integrable_const _).indicator (hA n)
    have hkey : ∫ B, (A n).indicator (fun B ↦ F (Y B (n + 1))) B ∂wienerMeasure ≤
        ∫ B, (A n).indicator (fun B ↦ F (Y B n) + c * h + C * (h * √(h : ℝ))) B
          ∂wienerMeasure := by
      have h1 (B : C(ℝ≥0, ℝ)) : F (Y B (n + 1)) =
          F (noiseFlow b (noise v (shiftPath (h * n) B)) (Y B n) h) := by
        rw [← noiseFlow_add hb hM]
        simp only [Y]
        congr 3
        push_cast
        ring
      simp only [h1]
      refine integral_indicator_shiftPath_le (X := E) (h * n) (hA n) (fun B ↦ ?_) (hYc n)
        (hYs le_rfl) (φ := fun p ↦ F (noiseFlow b (noise v p.1) p.2 h))
        (hF.continuous.comp (continuous_noiseFlow hb hM v h))
        (R := R + |c * h + C * (h * √(h : ℝ))|)
        (fun p ↦ (hR _).trans (le_add_of_nonneg_right (abs_nonneg _)))
        (g := fun x ↦ F x + c * h + C * (h * √(h : ℝ))) (by have := hF.continuous; fun_prop)
        (fun x ↦ ?_) fun B hB ↦ ?_
      · exact forall₂_congr fun i hi ↦ by rw [hYs hi]
      · rw [add_assoc]
        exact (norm_add_le _ _).trans (by gcongr; exacts [hR x, le_rfl])
      · refine (hshort (Y B n) h hh).trans ?_
        have h2 := hc (Y B n) (hB n le_rfl)
        have h3 := mul_le_mul_of_nonneg_left h2 h.coe_nonneg
        linarith
    have hsplit : (A n).indicator (fun B ↦ F (Y B n) + c * h + C * (h * √(h : ℝ))) =
        fun B ↦ (A n).indicator (fun B ↦ F (Y B n) + c * h) B +
          (A n).indicator (fun _ ↦ C * (h * √(h : ℝ))) B := by
      ext B
      by_cases hB : B ∈ A n <;> simp [hB]
    have hconst : ∫ B, (A n).indicator (fun _ ↦ C * (h * √(h : ℝ))) B ∂wienerMeasure ≤
        C * (h * √(h : ℝ)) := by
      refine (integral_mono hi3 (integrable_const _) fun B ↦
        indicator_le_self' (fun _ _ ↦ by positivity) B).trans ?_
      simp
    rw [hsplit, integral_add hi2 hi3] at hkey
    have hsum : ∫ B, G (n + 1) B ∂wienerMeasure = ∫ B, G n B ∂wienerMeasure +
        (∫ B, (A n).indicator (fun B ↦ F (Y B (n + 1))) B ∂wienerMeasure -
          ∫ B, (A n).indicator (fun B ↦ F (Y B n) + c * h) B ∂wienerMeasure) := by
      have hi4 : Integrable (fun B ↦ (A n).indicator (fun B ↦ F (Y B (n + 1))) B -
        (A n).indicator (fun B ↦ F (Y B n) + c * h) B) wienerMeasure := hi1.sub hi2
      rw [← integral_sub hi1 hi2, ← integral_add (hGi n) hi4]
      exact integral_congr_ae (ae_of_all _ (hstep n))
    rw [hsum]
    push_cast
    linarith

end Grid

/-! ## The exit formula -/

section Exit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : E → E} {v z : E} {K Ω : Set E}

/-- A function of class `Cⁿ` on an open set `Ω` agrees near a compact subset of `Ω` with a function
of class `Cⁿ` with compact support. -/
theorem exists_contDiff_eventuallyEq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {f : E → G} (hf : ContDiffOn ℝ n f Ω) :
    ∃ g : E → G, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨L₁, hL₁, hKL₁, hL₁Ω⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂Ω⟩ := exists_compact_between hL₁ hΩ hL₁Ω
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    (isOpen_interior (s := L₂)) hL₁.isClosed hL₁L₂
  refine ⟨fun x ↦ χ x • f x, contDiff_iff_contDiffAt.2 fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ Ω
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hΩ.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
      filter_upwards [hL₂.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hL₂Ω h)] with y hy
      have : χ y = 0 := by
        rw [← Function.notMem_support, hsupp]
        exact fun h ↦ hy (interior_subset h)
      rw [this, zero_smul]
  · refine HasCompactSupport.intro hL₂ fun x hx ↦ ?_
    have : χ x = 0 := by
      rw [← Function.notMem_support, hsupp]
      exact fun h ↦ hx (interior_subset h)
    rw [this, zero_smul]
  · filter_upwards [isOpen_interior.mem_nhds (hKL₁ hx)] with y hy
    rw [(hone y).1 (interior_subset hy), one_smul]

omit [FiniteDimensional ℝ E] in
theorem noiseGenerator_congr {b₁ : E → E} {F F₁ : E → ℝ} {x : E} (hb : b₁ x = b x)
    (hF : F₁ =ᶠ[𝓝 x] F) : noiseGenerator b₁ v F₁ x = noiseGenerator b v F x := by
  have h1 : (fun y ↦ lineDeriv ℝ F₁ y v) =ᶠ[𝓝 x] fun y ↦ lineDeriv ℝ F y v := by
    filter_upwards [eventually_eventually_nhds.2 hF] with y hy
    exact Filter.EventuallyEq.lineDeriv_eq hy
  rw [noiseGenerator, noiseGenerator, hb, hF.lineDeriv_eq, h1.lineDeriv_eq]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The mean of a function at the exit from a compact set.** Let `K` be a compact subset of the
open set `Ω`, let `b` be of class `C¹` on `Ω`, and let `z ∈ K`. Up to a time `σ`, there is a
solution `Z` of `Z_s = z + ∫₀ˢ b (Z_r) dr + (B_s - B_0) v` with values in `K`, where `B` is a
Brownian motion, such that `σ = t`, or `σ < t` and `Z_σ` is on the boundary of `K`. For every
function `F` of class `C³` on `Ω` with `∂_b F + ½ ∂_v ∂_v F ≤ c` on `K`, the mean of `F (Z_σ)` is at
most `F z + c E σ`. -/
theorem exists_exit (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hb : ContDiffOn ℝ 1 b Ω)
    (v : E) (hz : z ∈ K) (t : ℝ≥0) :
    ∃ (σ : C(ℝ≥0, ℝ) → ℝ≥0) (Z : C(ℝ≥0, ℝ) → ℝ → E), Measurable σ ∧
      Measurable (fun B ↦ Z B (σ B)) ∧
      (∀ B, σ B ≤ t ∧ IsNoiseSolution b (noise v B) (σ B) z (Z B) ∧
        (∀ s ∈ Icc (0 : ℝ) (σ B), Z B s ∈ K) ∧ (σ B = t ∨ Z B (σ B) ∈ frontier K)) ∧
      ∀ (F : E → ℝ) (c : ℝ), ContDiffOn ℝ 3 F Ω → (∀ x ∈ K, noiseGenerator b v F x ≤ c) →
        ∫ B, F (Z B (σ B)) ∂wienerMeasure ≤ F z + c * ∫ B, (σ B : ℝ) ∂wienerMeasure := by
  obtain ⟨b₁, hb₁, hb₁c, hb₁K⟩ := exists_contDiff_eventuallyEq (n := 1) hΩ hK hKΩ (by simpa using hb)
  obtain ⟨Λ, hΛ⟩ := hb₁.lipschitzWith_of_hasCompactSupport hb₁c (by simp)
  obtain ⟨M, hM⟩ := hb₁c.exists_bound_of_continuous hb₁.continuous
  have hKc := hK.isClosed
  let Z : C(ℝ≥0, ℝ) → ℝ → E := fun B ↦ noiseFlow b₁ (noise v B) z
  let σ : C(ℝ≥0, ℝ) → ℝ≥0 := fun B ↦ exitTime K t (Z B)
  have hZ (B) (T : ℝ) : IsNoiseSolution b₁ (noise v B) T z (Z B) :=
    isNoiseSolution_noiseFlow hΛ hM (continuous_noise v B) T z
  have hZc (B) : ContinuousOn (Z B) (Ici 0) := fun s hs ↦
    ((hZ B (s + 1)).continuousOn s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith : s < s + 1)))
        fun r hr ↦ hr)
  have hZ0 (B) : Z B 0 = z := by
    have h3 : noise v B 0 = 0 := by simpa using noise_coe v B 0
    rw [(hZ B 0).eq_add 0 ⟨le_rfl, le_rfl⟩, h3]
    simp
  have hZ0K (B) : Z B 0 ∈ K := by rwa [hZ0]
  have hZm (s : ℝ≥0) : Measurable fun B ↦ Z B s :=
    ((continuous_noiseFlow hΛ hM v s).comp (by fun_prop : Continuous fun B : C(ℝ≥0, ℝ) ↦
      (B, z))).measurable
  -- the exit times on the grids
  let I : ℕ → C(ℝ≥0, ℝ) → ℕ := fun N B ↦
    exitIndex K (fun i ↦ Z B ((t / (N + 1 : ℕ) * i : ℝ≥0) : ℝ)) (N + 1)
  have hIm (N : ℕ) : Measurable (I N) := by
    have h1 (n : ℕ) : Measurable fun B ↦
        exitIndex K (fun i ↦ Z B ((t / (N + 1 : ℕ) * i : ℝ≥0) : ℝ)) n := by
      induction n with
      | zero => exact measurable_const
      | succ n ih =>
        simp only [exitIndex]
        refine Measurable.ite ?_ measurable_const ih
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ hZm _ hKc.measurableSet
    exact h1 _
  let S : ℕ → C(ℝ≥0, ℝ) → ℝ≥0 := fun N B ↦ t / (N + 1 : ℕ) * (I N B : ℝ≥0)
  have hSm (N : ℕ) : Measurable (S N) :=
    measurable_const.mul (measurable_from_nat.comp (hIm N))
  have hSlim (B) : Tendsto (fun N ↦ S N B) atTop (𝓝 (σ B)) := tendsto_exitIndex hKc (hZc B)
  have hSle (N B) : S N B ≤ t := by
    calc S N B ≤ t / (N + 1 : ℕ) * (N + 1 : ℕ) := by
          simp only [S]
          gcongr
          exact (exitIndex_spec K _ (N + 1)).1
      _ = t := div_mul_cancel₀ _ (by positivity)
  have hZSm (N : ℕ) : Measurable fun B ↦ Z B (S N B) := by
    have h1 : Measurable fun p : C(ℝ≥0, ℝ) × ℕ ↦ Z p.1 ((t / (N + 1 : ℕ) * p.2 : ℝ≥0) : ℝ) :=
      measurable_from_prod_countable_left fun i ↦ hZm (t / (N + 1 : ℕ) * i)
    exact h1.comp (measurable_id.prodMk (hIm N))
  have hZSlim (B) : Tendsto (fun N ↦ Z B (S N B)) atTop (𝓝 (Z B (σ B))) := by
    have h1 : Continuous fun s : ℝ≥0 ↦ Z B s :=
      (hZc B).comp_continuous (by fun_prop) fun s ↦ s.2
    exact (h1.tendsto _).comp (hSlim B)
  have hσm : Measurable σ := measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.2 hSlim)
  refine ⟨σ, Z, hσm, measurable_of_tendsto_metrizable hZSm (tendsto_pi_nhds.2 hZSlim),
    fun B ↦ ⟨exitTime_le K t _, ⟨(hZ B _).continuousOn, fun s hs ↦ ?_⟩,
      fun s hs ↦ mem_of_le_exitTime hKc (hZc B) (hZ0K B) hs.1 hs.2,
      exitTime_eq_or_mem_frontier hKc (hZc B) (hZ0K B)⟩, fun F c hF hc ↦ ?_⟩
  · rw [(hZ B _).eq_add s hs]
    congr 2
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    exact (hb₁K _ (mem_of_le_exitTime hKc (hZc B) (hZ0K B) hr.1 (hr.2.trans hs.2))).eq_of_nhds
  obtain ⟨F₁, hF₁, hF₁c, hF₁K⟩ := exists_contDiff_eventuallyEq (n := 3) hΩ hK hKΩ
    (by simpa using hF)
  replace hF₁ : ContDiff ℝ 3 F₁ := by simpa using hF₁
  obtain ⟨R, hR⟩ := hF₁c.exists_bound_of_continuous hF₁.continuous
  obtain ⟨C, hC, hgrid⟩ := integral_exitIndex_le (v := v) (c := c) hKc hΛ hM hF₁ hF₁c fun x hx ↦
    (noiseGenerator_congr (hb₁K x hx).eq_of_nhds (hF₁K x hx)).trans_le (hc x hx)
  -- the limit of the estimates on the grids
  have hh : Tendsto (fun N : ℕ ↦ t / (N + 1 : ℕ)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ ↦ t / (N : ℝ≥0)) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      simpa using tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)
    exact h.comp (tendsto_add_atTop_nat 1)
  have hlim1 : Tendsto (fun N ↦ ∫ B, (F₁ (Z B (S N B)) - c * S N B) ∂wienerMeasure) atTop
      (𝓝 (∫ B, (F₁ (Z B (σ B)) - c * σ B) ∂wienerMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ R + |c| * t) (fun N ↦ ?_)
      (integrable_const _) (fun N ↦ ae_of_all _ fun B ↦ ?_) (ae_of_all _ fun B ↦ ?_)
    · exact ((hF₁.continuous.measurable.comp (hZSm N)).sub
        (measurable_const.mul (hSm N).coe_nnreal_real)).aestronglyMeasurable
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Real.norm_eq_abs c, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      gcongr
      exacts [hR _, hSle N B]
    · exact ((hF₁.continuous.tendsto _).comp (hZSlim B)).sub
        (((NNReal.continuous_coe.tendsto _).comp (hSlim B)).const_mul c)
  have hlim2 : Tendsto (fun N : ℕ ↦ F₁ z + ((N + 1 : ℕ) : ℝ) *
      (C * ((t / (N + 1 : ℕ) : ℝ≥0) * √((t / (N + 1 : ℕ) : ℝ≥0) : ℝ)))) atTop (𝓝 (F₁ z)) := by
    have h1 : (fun N : ℕ ↦ F₁ z + ((N + 1 : ℕ) : ℝ) *
        (C * ((t / (N + 1 : ℕ) : ℝ≥0) * √((t / (N + 1 : ℕ) : ℝ≥0) : ℝ)))) =
        fun N : ℕ ↦ F₁ z + C * t * √((t / (N + 1 : ℕ) : ℝ≥0) : ℝ) := by
      ext N
      push_cast
      field_simp
    rw [h1]
    have h2 : Tendsto (fun N : ℕ ↦ √((t / (N + 1 : ℕ) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      have h3 := (Real.continuous_sqrt.comp NNReal.continuous_coe).tendsto 0
      rw [Function.comp_apply, NNReal.coe_zero, Real.sqrt_zero] at h3
      exact h3.comp hh
    simpa using (h2.const_mul (C * t)).const_add (F₁ z)
  have h1 : ∀ᶠ N : ℕ in atTop, t / (N + 1 : ℕ) ≤ 1 := hh.eventually_le_const zero_lt_one
  have h2 := le_of_tendsto_of_tendsto hlim1 hlim2 (h1.mono fun N hN ↦ hgrid z _ hN (N + 1))
  have hFz (x) (hx : x ∈ K) : F₁ x = F x := (hF₁K x hx).eq_of_nhds
  have hσK (B) : Z B (σ B) ∈ K :=
    mem_of_le_exitTime hKc (hZc B) (hZ0K B) (NNReal.coe_nonneg _) le_rfl
  have hi1 : Integrable (fun B ↦ F₁ (Z B (σ B))) wienerMeasure :=
    Integrable.of_bound (hF₁.continuous.measurable.comp (measurable_of_tendsto_metrizable hZSm
      (tendsto_pi_nhds.2 hZSlim))).aestronglyMeasurable R (ae_of_all _ fun B ↦ hR _)
  have hi2 : Integrable (fun B ↦ c * (σ B : ℝ)) wienerMeasure :=
    (Integrable.of_bound hσm.coe_nnreal_real.aestronglyMeasurable (t : ℝ)
      (ae_of_all _ fun B ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_coe.2 (exitTime_le K t _))).const_mul c
  rw [integral_sub hi1 hi2, integral_const_mul, hFz z hz] at h2
  simp only [fun B ↦ hFz _ (hσK B)] at h2
  linarith

end Exit

end TruthMines.Core.Probability.StatMech
