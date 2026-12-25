module

public import TruthMines.Core.Probability.StatMech.Loewner.ExitTime
public import TruthMines.Core.Probability.StatMech.Loewner.ShortTime

/-!
# The mean of a function at the exit from a compact set

Let `Ω` be an open set in a finite-dimensional space, let `K ⊆ Ω` be compact, and let `b` be a
vector field of class `C¹` on `Ω`. Let `Z` solve

`Z_t = z + ∫₀ᵗ b (Z_s) ds + (B_t - B_0) v`

for a Brownian motion `B` and a point `z ∈ K`, up to a time `σ ≤ t` such that `Z` stays in `K` up to
time `σ`, and `σ = t` or `Z_σ` is in the boundary of `K`. Such a solution exists, and `σ` can be
chosen measurable. If `F` is of class `C³` on `Ω` and
`L F = ∂_b F + ½ ∂_v ∂_v F ≤ c` on `K`, then

`E F (Z_σ) ≤ F z + c E σ`

(`exists_exit`). This is Dynkin's formula, for inequalities. The noise is additive, so the proof
needs no stochastic integral: it uses the short-time estimate of `ShortTime.lean` on a grid of
times, the independence of the increments of `B` from the past, and dominated convergence.

Reference: D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
Section VII.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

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

theorem integral_hittingBtwn_le [CompleteSpace E] (hK : IsClosed K) (hb : LipschitzWith Λ b)
    (hM : ∀ x, ‖b x‖ ≤ M) (hF : ContDiff ℝ 3 F) (hFc : HasCompactSupport F)
    (hc : ∀ x ∈ K, noiseGenerator b v F x ≤ c) :
    ∃ C, 0 ≤ C ∧ ∀ (z : E) (h : ℝ≥0), h ≤ 1 → ∀ n : ℕ,
      let Y : ℕ → C(ℝ≥0, ℝ) → E := fun i B ↦ noiseFlow b (noise v B) z ((h * i : ℝ≥0) : ℝ)
      let τ := hittingBtwn Y Kᶜ 0 n
      ∫ B, (F (Y (τ B) B) - c * (h * ((τ B : ℕ) : ℝ≥0) : ℝ≥0)) ∂wienerMeasure ≤
        F z + n * (C * (h * √(h : ℝ))) := by
  obtain ⟨C, hC, hshort⟩ := exists_integral_noiseFlow_le hb hM hF hFc v
  obtain ⟨R, hR⟩ := hFc.exists_bound_of_continuous hF.continuous
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  refine ⟨C, hC, fun z h hh n ↦ ?_⟩
  set Y : ℕ → C(ℝ≥0, ℝ) → E := fun i B ↦ noiseFlow b (noise v B) z ((h * i : ℝ≥0) : ℝ) with hY
  have hYc (i : ℕ) : Continuous fun B ↦ Y i B :=
    (continuous_noiseFlow hb hM v (h * i)).comp (by fun_prop : Continuous fun B : C(ℝ≥0, ℝ) ↦
      (B, z))
  let A : ℕ → Set C(ℝ≥0, ℝ) := fun n ↦ {B | ∀ i ≤ n, Y i B ∈ K}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (hK.preimage (hYc i)).measurableSet
  have hYs {i n : ℕ} (hi : i ≤ n) (B : C(ℝ≥0, ℝ)) : Y i (stopPath (h * n) B) = Y i B :=
    noiseFlow_stopPath hb hM v B z (by gcongr)
  let G : ℕ → C(ℝ≥0, ℝ) → ℝ := fun n B ↦
    F (Y (hittingBtwn Y Kᶜ 0 n B) B) - c * (h * ((hittingBtwn Y Kᶜ 0 n B : ℕ) : ℝ≥0) : ℝ≥0)
  have hstep (n : ℕ) (B : C(ℝ≥0, ℝ)) : G (n + 1) B = G n B +
      ((A n).indicator (fun B ↦ F (Y (n + 1) B)) B -
        (A n).indicator (fun B ↦ F (Y n B) + c * h) B) := by
    by_cases hB : B ∈ A n
    · have h1 : hittingBtwn Y Kᶜ 0 n B = n :=
        hittingBtwn_eq_end_iff.2 fun ⟨j, hj, hj'⟩ ↦ absurd (hB j hj.2) hj'
      have h2 : hittingBtwn Y Kᶜ 0 (n + 1) B = n + 1 := by
        by_contra hne
        have hlt : hittingBtwn Y Kᶜ 0 (n + 1) B < n + 1 := lt_of_le_of_ne (hittingBtwn_le B) hne
        obtain ⟨j, hj, hj'⟩ := (hittingBtwn_lt_iff (n + 1) le_rfl).1 hlt
        exact hj' (hB j (Nat.lt_succ_iff.1 hj.2))
      simp only [G, h1, h2, indicator_of_mem hB]
      push_cast
      ring
    · have hex : ∃ j ∈ Icc 0 n, Y j B ∈ Kᶜ := by
        simp only [A, mem_ofPred_eq, not_forall] at hB
        obtain ⟨j, hj, hj'⟩ := hB
        exact ⟨j, ⟨Nat.zero_le _, hj⟩, hj'⟩
      have h1 : hittingBtwn Y Kᶜ 0 (n + 1) B = hittingBtwn Y Kᶜ 0 n B :=
        (hittingBtwn_eq_hittingBtwn_of_exists n.le_succ hex).symm
      simp only [G, h1, indicator_of_notMem hB]
      ring
  have hGi (n : ℕ) : Integrable (G n) wienerMeasure := by
    induction n with
    | zero =>
      have h1 : G 0 = fun B ↦ F (Y 0 B) := by
        ext B
        simp [G, hittingBtwn_of_le (le_refl (0 : ℕ))]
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
      rw [noise_zero] at h2
      simp only [G, hittingBtwn_of_le (le_refl (0 : ℕ)), Y]
      simp [h2]
    rw [h1]
    simp
  | succ n ih =>
    have hi1 : Integrable ((A n).indicator fun B ↦ F (Y (n + 1) B)) wienerMeasure :=
      (Integrable.of_bound (hF.continuous.comp (hYc (n + 1))).aestronglyMeasurable R
        (ae_of_all _ fun B ↦ hR _)).indicator (hA n)
    have hi2 : Integrable ((A n).indicator fun B ↦ F (Y n B) + c * h) wienerMeasure :=
      ((Integrable.of_bound (hF.continuous.comp (hYc n)).aestronglyMeasurable R
        (ae_of_all _ fun B ↦ hR _)).add (integrable_const _)).indicator (hA n)
    have hi3 : Integrable ((A n).indicator fun _ ↦ C * (h * √(h : ℝ))) wienerMeasure :=
      (integrable_const _).indicator (hA n)
    have hkey : ∫ B, (A n).indicator (fun B ↦ F (Y (n + 1) B)) B ∂wienerMeasure ≤
        ∫ B, (A n).indicator (fun B ↦ F (Y n B) + c * h + C * (h * √(h : ℝ))) B
          ∂wienerMeasure := by
      have h1 (B : C(ℝ≥0, ℝ)) : F (Y (n + 1) B) =
          F (noiseFlow b (noise v (shiftPath (h * n) B)) (Y n B) h) := by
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
      · refine (hshort (Y n B) h hh).trans ?_
        have h2 := hc (Y n B) (hB n le_rfl)
        have h3 := mul_le_mul_of_nonneg_left h2 h.coe_nonneg
        linarith
    have hsplit : (A n).indicator (fun B ↦ F (Y n B) + c * h + C * (h * √(h : ℝ))) =
        fun B ↦ (A n).indicator (fun B ↦ F (Y n B) + c * h) B +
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
        (∫ B, (A n).indicator (fun B ↦ F (Y (n + 1) B)) B ∂wienerMeasure -
          ∫ B, (A n).indicator (fun B ↦ F (Y n B) + c * h) B ∂wienerMeasure) := by
      have hi4 : Integrable (fun B ↦ (A n).indicator (fun B ↦ F (Y (n + 1) B)) B -
        (A n).indicator (fun B ↦ F (Y n B) + c * h) B) wienerMeasure := hi1.sub hi2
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
  obtain ⟨b₁, hb₁, hb₁c, hb₁K⟩ :=
    exists_contDiff_eventuallyEq (n := 1) hΩ hK hKΩ (by simpa using hb)
  obtain ⟨Λ, hΛ⟩ := hb₁.lipschitzWith_of_hasCompactSupport hb₁c (by simp)
  obtain ⟨M, hM⟩ := hb₁c.exists_bound_of_continuous hb₁.continuous
  have hKc := hK.isClosed
  let Z : C(ℝ≥0, ℝ) → ℝ → E := fun B ↦ noiseFlow b₁ (noise v B) z
  let σ : C(ℝ≥0, ℝ) → ℝ≥0 := hittingBtwn (fun s B ↦ Z B s) Kᶜ 0 t
  have hexit (B) : ContinuousOn (Z B) (Ici 0) ∧
      IsNoiseSolution b (noise v B) (σ B) z (Z B) ∧
      (∀ s ∈ Icc (0 : ℝ) (σ B), Z B s ∈ K) ∧ (σ B = t ∨ Z B (σ B) ∈ frontier K) := by
    have h := isNoiseSolution_hittingBtwn hKc hΛ hM (fun x hx ↦ (hb₁K x hx).eq_of_nhds)
      (continuous_noise v B) (noise_zero v B) hz t
    have heq : hittingBtwn (fun (s : ℝ≥0) (_ : Unit) ↦ noiseFlow b₁ (noise v B) z s) Kᶜ 0 t () =
        σ B := by
      simp only [σ, Z, hittingBtwn_def]
    simpa only [Z, heq] using h
  have hZc (B) : ContinuousOn (Z B) (Ici 0) := (hexit B).1
  have hZnn (B) : Continuous fun s : ℝ≥0 ↦ Z B s :=
    (hZc B).comp_continuous (by fun_prop) fun s ↦ s.2
  have hZm (s : ℝ≥0) : Measurable fun B ↦ Z B s :=
    ((continuous_noiseFlow hΛ hM v s).comp (by fun_prop : Continuous fun B : C(ℝ≥0, ℝ) ↦
      (B, z))).measurable
  -- the exit times on the grids
  let I : ℕ → C(ℝ≥0, ℝ) → ℕ := fun N ↦
    hittingBtwn (fun (i : ℕ) B ↦ Z B ((t / (N + 1 : ℕ) * (i : ℝ≥0) : ℝ≥0) : ℝ)) Kᶜ (0 : ℕ) (N + 1)
  have hIm (N : ℕ) : Measurable (I N) := by
    have hle_m (k : ℕ) : MeasurableSet {B | I N B ≤ k} := by
      rcases le_or_gt (N + 1) k with hk | hk
      · convert MeasurableSet.univ
        exact eq_univ_of_forall fun B ↦ (hittingBtwn_le B).trans hk
      · have hset : {B | I N B ≤ k} =
            ⋃ j ∈ Icc 0 k, (fun B ↦ Z B ((t / (N + 1 : ℕ) * (j : ℝ≥0) : ℝ≥0) : ℝ)) ⁻¹' Kᶜ := by
          ext B
          simpa only [mem_ofPred_eq, mem_iUnion, mem_preimage, I, exists_prop] using
            hittingBtwn_le_iff_of_lt (u := fun (i : ℕ) B ↦
              Z B ((t / (N + 1 : ℕ) * (i : ℝ≥0) : ℝ≥0) : ℝ)) (s := Kᶜ) (n := 0) (ω := B) k hk
        rw [hset]
        exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
          hZm _ hKc.measurableSet.compl
    have hsing (k : ℕ) : MeasurableSet (I N ⁻¹' {k}) := by
      cases k with
      | zero =>
        convert hle_m 0 using 1
        ext B
        simp
      | succ k =>
        convert (hle_m (k + 1)).diff (hle_m k) using 1
        ext B
        simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq, not_le]
        omega
    intro s _
    have hs : I N ⁻¹' s = ⋃ k ∈ s, I N ⁻¹' {k} := by
      ext B
      simp
    rw [hs]
    exact MeasurableSet.biUnion (to_countable s) fun k _ ↦ hsing k
  let S : ℕ → C(ℝ≥0, ℝ) → ℝ≥0 := fun N B ↦ t / (N + 1 : ℕ) * ((I N B : ℕ) : ℝ≥0)
  have hSm (N : ℕ) : Measurable (S N) :=
    measurable_const.mul (measurable_from_nat.comp (hIm N))
  have hSlim (B) : Tendsto (fun N ↦ S N B) atTop (𝓝 (σ B)) := by
    have h := tendsto_hittingBtwn_grid (u := fun (s : ℝ≥0) B ↦ Z B s) (ω := B) hKc (hZnn B) t
    exact h
  have hSle (N B) : S N B ≤ t := by
    have hIle : I N B ≤ N + 1 := hittingBtwn_le B
    calc S N B ≤ t / (N + 1 : ℕ) * (N + 1 : ℕ) := by
          simp only [S]
          gcongr
      _ = t := div_mul_cancel₀ _ (by positivity)
  have hZSm (N : ℕ) : Measurable fun B ↦ Z B (S N B) := by
    have h1 : Measurable fun p : C(ℝ≥0, ℝ) × ℕ ↦ Z p.1 ((t / (N + 1 : ℕ) * p.2 : ℝ≥0) : ℝ) :=
      measurable_from_prod_countable_left fun i ↦ hZm (t / (N + 1 : ℕ) * i)
    exact h1.comp (measurable_id.prodMk (hIm N))
  have hZSlim (B) : Tendsto (fun N ↦ Z B (S N B)) atTop (𝓝 (Z B (σ B))) :=
    ((hZnn B).tendsto _).comp (hSlim B)
  have hσm : Measurable σ := measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.2 hSlim)
  have hσle (B) : σ B ≤ t := hittingBtwn_le B
  have hZσm : Measurable (fun B ↦ Z B (σ B)) :=
    measurable_of_tendsto_metrizable hZSm (tendsto_pi_nhds.2 hZSlim)
  refine ⟨σ, Z, hσm, hZσm, fun B ↦ ⟨hσle B, (hexit B).2⟩, fun F c hF hc ↦ ?_⟩
  obtain ⟨F₁, hF₁, hF₁c, hF₁K⟩ := exists_contDiff_eventuallyEq (n := 3) hΩ hK hKΩ
    (by simpa using hF)
  replace hF₁ : ContDiff ℝ 3 F₁ := by simpa using hF₁
  obtain ⟨R, hR⟩ := hF₁c.exists_bound_of_continuous hF₁.continuous
  obtain ⟨C, hC, hgrid⟩ := integral_hittingBtwn_le (v := v) (c := c) hKc hΛ hM hF₁ hF₁c fun x hx ↦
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
  have hσK (B) : Z B (σ B) ∈ K := (hexit B).2.2.1 _ ⟨NNReal.coe_nonneg _, le_rfl⟩
  have hi1 : Integrable (fun B ↦ F₁ (Z B (σ B))) wienerMeasure :=
    Integrable.of_bound (hF₁.continuous.measurable.comp (measurable_of_tendsto_metrizable hZSm
      (tendsto_pi_nhds.2 hZSlim))).aestronglyMeasurable R (ae_of_all _ fun B ↦ hR _)
  have hi2 : Integrable (fun B ↦ c * (σ B : ℝ)) wienerMeasure :=
    (Integrable.of_bound hσm.coe_nnreal_real.aestronglyMeasurable (t : ℝ)
      (ae_of_all _ fun B ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_coe.2 (hσle B))).const_mul c
  rw [integral_sub hi1 hi2, integral_const_mul, hFz z hz] at h2
  simp only [fun B ↦ hFz _ (hσK B)] at h2
  linarith

end Exit

end TruthMines.Core.Probability.StatMech
