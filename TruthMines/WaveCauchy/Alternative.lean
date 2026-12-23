import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TruthMines.WaveCauchy.TruncatedEquation
import TruthMines.WaveComparison.BlowupRate

/-!
# Global existence or two-sided blowup for the defocusing wave equation in three dimensions

Let `p ≥ 3` be odd and let `u₀, u₁` be smooth with compact support on `ℝ³`. Then the equation
`u_tt - Δu + u ^ p = 0` with data `(u₀, u₁)` either has a global classical solution, or it has a
classical solution on a bounded interval `[0, T)` that blows up near some point `y` on both sides:
near `(T, y)` both the positive and the negative part of `u` exceed the rate of every
`κ (T - t) ^ (-2 / (p - 1))` with `κ ^ (p - 1) < 2 (p + 1) / (p - 1)²`.

No restriction on the size of the data and no symmetry is assumed. For `p = 7` this is the
energy-supercritical equation, for which it is not known whether the second case occurs.

## Main statements

* `global_or_two_sided_blowup`: the alternative.
* `global_of_negative_part_bound`: a bound for the negative part of all solutions, at a rate
  strictly below the one above, implies global existence for all data.
-/

open MeasureTheory Set Filter TruthMines.Core.OrthogonalHaar TruthMines.WaveComparison
open scoped ContDiff Laplacian Topology

namespace TruthMines.WaveCauchy

/-- A smooth function with compact support that agrees with `s ^ p` for `|s| ≤ M`. -/
theorem exists_truncated_pow {p : ℕ} (hp : p ≠ 0) {M : ℝ} (hM : 0 < M) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ G 0 = 0 ∧ ∀ s, |s| ≤ M → G s = s ^ p := by
  let χ : ContDiffBump (0 : ℝ) := ⟨M, M + 1, hM, by linarith⟩
  refine ⟨fun s => χ s * s ^ p, χ.contDiff.mul (contDiff_id.pow p), χ.hasCompactSupport.mul_right,
    by simp [hp], fun s hs => ?_⟩
  have h1 : χ s = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hs)
  simp only [h1, one_mul]

/-- `U` is a `C²` function on space-time with data `(u₀, u₁)` at `t = 0` that solves the equation
for `0 ≤ t ≤ T`. -/
structure SolvesUpTo (p : ℕ) (u₀ u₁ : E3 → ℝ) (T : ℝ) (U : ℝ → E3 → ℝ) : Prop where
  smooth : ContDiff ℝ 2 (fun z : ℝ × E3 => U z.1 z.2)
  init : ∀ x, U 0 x = u₀ x
  init' : ∀ x, HasDerivAt (fun t => U t x) (u₁ x) 0
  eqn : ∀ t ∈ Icc 0 T, ∀ x, waveOp U t x + U t x ^ p = 0

section Continuation

variable {p : ℕ} {u₀ u₁ : E3 → ℝ} {T T' : ℝ} {U V : ℝ → E3 → ℝ}

theorem SolvesUpTo.eq (hU : SolvesUpTo p u₀ u₁ T U) (hV : SolvesUpTo p u₀ u₁ T' V) {t : ℝ}
    (ht : t ∈ Icc 0 T) (ht' : t ∈ Icc 0 T') (x : E3) : U t x = V t x :=
  eq_of_data_eq (F := fun s => s ^ p) (contDiff_id.pow p) hU.smooth hV.smooth (x₀ := x)
    (R := t + 1) (S := t) (fun y _ => (hU.init y).trans (hV.init y).symm)
    (fun y _ => ⟨u₁ y, hU.init' y, hV.init' y⟩)
    (fun s hs y _ => hU.eqn s ⟨hs.1, hs.2.trans ht.2⟩ y)
    (fun s hs y _ => hV.eqn s ⟨hs.1, hs.2.trans ht'.2⟩ y) t ⟨ht.1, le_rfl⟩ x (by simp)

/-- **Continuation.** Solutions that are bounded uniformly on `[0, T)` extend beyond `T`. -/
theorem exists_extension (hp : p ≠ 0) (h₀ : ContDiff ℝ ∞ u₀) (h₁ : ContDiff ℝ ∞ u₁)
    (hc₀ : HasCompactSupport u₀) (hc₁ : HasCompactSupport u₁) {M : ℝ} (hT : 0 ≤ T)
    (h₀M : ∀ x, |u₀ x| ≤ M)
    (hM : ∀ t ∈ Ico 0 T, ∃ U, SolvesUpTo p u₀ u₁ t U ∧ ∀ s ∈ Icc 0 t, ∀ x, |U s x| ≤ M) :
    ∃ T' > T, ∃ U, SolvesUpTo p u₀ u₁ T' U := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (h₀M 0)
  obtain ⟨G, hG, hGc, hG0, hGp⟩ := exists_truncated_pow hp (show 0 < M + 1 by linarith)
  obtain ⟨V, hVs, hV0, hV1, hV⟩ := exists_truncated_solution hG hGc h₀ h₁ hc₀ hc₁
    (show 0 ≤ T + 1 by linarith)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  -- the truncated solution satisfies the bound up to time `T`
  have hlt : ∀ t ∈ Ico 0 T, ∀ x, |V t x| ≤ M := by
    intro t ht x
    obtain ⟨U, hU, hUM⟩ := hM t ht
    have h2 : V t x = U t x :=
      eq_of_data_eq hG1 hVs hU.smooth (x₀ := x) (R := t + 1) (S := t)
        (fun y _ => (hV0 y).trans (hU.init y).symm) (fun y _ => ⟨u₁ y, hV1 y, hU.init' y⟩)
        (fun s hs y _ => hV s ⟨hs.1, by linarith [hs.2, ht.2]⟩ y)
        (fun s hs y _ => by
          rw [hGp _ ((hUM s hs y).trans (by linarith))]
          exact hU.eqn s hs y) t ⟨ht.1, le_rfl⟩ x (by simp)
    rw [h2]
    exact hUM t ⟨ht.1, le_rfl⟩ x
  have hle : ∀ t ∈ Icc 0 T, ∀ x, |V t x| ≤ M := by
    intro t ht x
    rcases hT.eq_or_lt with h | h
    · have ht0 : t = 0 := le_antisymm (by rw [h]; exact ht.2) ht.1
      rw [ht0, hV0]
      exact h₀M x
    · have hcl : IsClosed {s : ℝ | |V s x| ≤ M} :=
        isClosed_le (hVs.continuous.comp (f := fun s : ℝ => ((s, x) : ℝ × E3)) (by fun_prop)).abs
          continuous_const
      have hsub : closure (Ico 0 T) ⊆ {s : ℝ | |V s x| ≤ M} :=
        hcl.closure_subset_iff.2 fun s hs => hlt s hs x
      rw [closure_Ico h.ne] at hsub
      exact hsub ht
  -- the support stays in a fixed ball
  obtain ⟨R, hR⟩ := (hc₀.isCompact.union hc₁.isCompact).isBounded.subset_closedBall (0 : E3)
  have hz₀ : ∀ x, R < ‖x‖ → u₀ x = 0 := fun x hx => by
    by_contra hne
    have h2 := hR (Or.inl (subset_tsupport _ hne))
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    linarith
  have hz₁ : ∀ x, R < ‖x‖ → u₁ x = 0 := fun x hx => by
    by_contra hne
    have h2 := hR (Or.inr (subset_tsupport _ hne))
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    linarith
  have hsupp := eq_zero_of_data_eq_zero hG1 hG0 hVs (R := R) (S := T + 1)
    (fun x hx => (hV0 x).trans (hz₀ x hx)) (fun x hx => hz₁ x hx ▸ hV1 x) hV
  -- uniform continuity gives the bound `M + 1` slightly beyond `T`
  have hK : IsCompact (Icc 0 (T + 1) ×ˢ Metric.closedBall (0 : E3) (R + T + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have huc := hK.uniformContinuousOn_of_continuous hVs.continuous.continuousOn
  obtain ⟨δ, hδ, hδV⟩ := Metric.uniformContinuousOn_iff.1 huc 1 one_pos
  have hεpos : 0 < min 1 (δ / 2) := lt_min one_pos (by linarith)
  refine ⟨T + min 1 (δ / 2), by linarith, V, hVs, hV0, hV1, fun t ht x => ?_⟩
  have ht1 : t ∈ Icc 0 (T + 1) := ⟨ht.1, ht.2.trans (by linarith [min_le_left 1 (δ / 2)])⟩
  have hb : |V t x| ≤ M + 1 := by
    rcases le_or_gt t T with h | h
    · exact (hle t ⟨ht.1, h⟩ x).trans (by linarith)
    · rcases le_or_gt ‖x‖ (R + T + 1) with hx | hx
      · have hxm : x ∈ Metric.closedBall (0 : E3) (R + T + 1) := by
          rwa [Metric.mem_closedBall, dist_zero_right]
        have h2 := hδV (t, x) ⟨ht1, hxm⟩ (T, x) ⟨⟨hT, by linarith⟩, hxm⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_pos (by linarith)]
          linarith [ht.2, min_le_right 1 (δ / 2)])
        rw [Real.dist_eq] at h2
        have h3 := hle T ⟨hT, le_rfl⟩ x
        have h4 := abs_sub_abs_le_abs_sub (V t x) (V T x)
        simp only at h2
        linarith
      · rw [hsupp t ht1 x (by linarith [ht1.2]), abs_zero]
        linarith
  rw [← hGp _ hb]
  exact hV t ht1 x

end Continuation

section Glue

variable {p : ℕ} {u₀ u₁ : E3 → ℝ}

/-- `u` is a classical solution on the time interval `I` with data `(u₀, u₁)` at `t = 0`: it is `C²`
on `I × ℝ³` (up to `t = 0`), takes the data, and satisfies the equation for `t > 0`. -/
structure IsClassicalSolution (p : ℕ) (u₀ u₁ : E3 → ℝ) (I : Set ℝ) (u : ℝ → E3 → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (I ×ˢ univ)
  init : ∀ x, u 0 x = u₀ x
  init' : ∀ x, HasDerivWithinAt (fun t => u t x) (u₁ x) I 0
  equation : ∀ t ∈ I, 0 < t → ∀ x,
    iteratedDeriv 2 (fun s => u s x) t - Δ (u t) x + u t x ^ p = 0

open Classical in
/-- The function glued from the solutions on bounded time intervals. -/
noncomputable def glued (p : ℕ) (u₀ u₁ : E3 → ℝ) (t : ℝ) : E3 → ℝ :=
  if h : ∃ (T : ℝ) (U : ℝ → E3 → ℝ), t < T ∧ SolvesUpTo p u₀ u₁ T U then h.choose_spec.choose t
  else 0

theorem glued_eq {T : ℝ} {U : ℝ → E3 → ℝ} (hU : SolvesUpTo p u₀ u₁ T U) {t : ℝ}
    (ht : t ∈ Ico 0 T) : glued p u₀ u₁ t = U t := by
  have h : ∃ (T : ℝ) (U : ℝ → E3 → ℝ), t < T ∧ SolvesUpTo p u₀ u₁ T U := ⟨T, U, ht.2, hU⟩
  rw [glued, dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
  funext x
  exact h2.eq hU ⟨ht.1, h1.le⟩ ⟨ht.1, ht.2.le⟩ x

theorem isClassicalSolution_glued {I : Set ℝ} (hI : I ⊆ Ici 0) (h0 : (0 : ℝ) ∈ I)
    (h : ∀ t ∈ I, ∃ (T : ℝ) (U : ℝ → E3 → ℝ), t < T ∧ SolvesUpTo p u₀ u₁ T U) :
    IsClassicalSolution p u₀ u₁ I (glued p u₀ u₁) := by
  refine ⟨?_, fun x => ?_, fun x => ?_, fun t ht htpos x => ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    obtain ⟨T, U, htT, hU⟩ := h t ht
    have hev : (fun z : ℝ × E3 => glued p u₀ u₁ z.1 z.2) =ᶠ[𝓝[I ×ˢ univ] (t, x)]
        fun z => U z.1 z.2 := by
      have hopen : {z : ℝ × E3 | z.1 < T} ∈ 𝓝 ((t, x) : ℝ × E3) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds htT
      filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with z hz hzI
      exact congrFun (glued_eq hU ⟨hI hzI.1, hz⟩) z.2
    exact hU.smooth.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hev
      (congrFun (glued_eq hU ⟨hI ht, htT⟩) x)
  · obtain ⟨T, U, htT, hU⟩ := h 0 h0
    rw [glued_eq hU ⟨le_rfl, htT⟩]
    exact hU.init x
  · obtain ⟨T, U, htT, hU⟩ := h 0 h0
    have hev : (fun t => glued p u₀ u₁ t x) =ᶠ[𝓝[I] 0] fun t => U t x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT), self_mem_nhdsWithin] with s hs
        hsI
      exact congrFun (glued_eq hU ⟨hI hsI, hs⟩) x
    exact (hU.init' x).hasDerivWithinAt.congr_of_eventuallyEq hev
      (congrFun (glued_eq hU ⟨le_rfl, htT⟩) x)
  · obtain ⟨T, U, htT, hU⟩ := h t ht
    have hev : (fun s => glued p u₀ u₁ s x) =ᶠ[𝓝 t] fun s => U s x := by
      filter_upwards [Ioo_mem_nhds htpos htT] with s hs
      exact congrFun (glued_eq hU ⟨hs.1.le, hs.2⟩) x
    rw [hev.iteratedDeriv_eq 2, glued_eq hU ⟨htpos.le, htT⟩]
    exact hU.eqn t ⟨htpos.le, htT.le⟩ x

end Glue

section Main

variable {p : ℕ} {u₀ u₁ : E3 → ℝ}

/-- **Global existence or two-sided blowup.** For `p ≥ 3` odd and smooth compactly supported data on
`ℝ³`, the equation `u_tt - Δu + u ^ p = 0` has a global classical solution, or a classical solution
on some `[0, T)` for which there is a point `y` such that in every neighbourhood
`‖x - y‖ ≤ T - t + δ` of the backward light cone of `(T, y)` and arbitrarily close to time `T` both
signs of `u` reach `(T - t)² u ^ (p - 1) > c`, for every `c < 2 (p + 1) / (p - 1)²`. -/
theorem global_or_two_sided_blowup (hp : Odd p) (hp3 : 3 ≤ p) (h₀ : ContDiff ℝ ∞ u₀)
    (h₁ : ContDiff ℝ ∞ u₁) (hc₀ : HasCompactSupport u₀) (hc₁ : HasCompactSupport u₁) :
    (∃ u, IsClassicalSolution p u₀ u₁ (Ici 0) u) ∨
      ∃ T > 0, ∃ u, IsClassicalSolution p u₀ u₁ (Ico 0 T) u ∧ ∃ y : E3, ∀ δ > 0,
        ∀ c < 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2, ∀ t₂ ∈ Ico 0 T,
          (∃ t ∈ Ico t₂ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ 0 < u t x ∧
            c < (T - t) ^ 2 * u t x ^ (p - 1)) ∧
          ∃ t ∈ Ico t₂ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ u t x < 0 ∧
            c < (T - t) ^ 2 * u t x ^ (p - 1) := by
  have hp0 : p ≠ 0 := by omega
  obtain ⟨M₀, hM₀⟩ := hc₀.exists_bound_of_continuous h₀.continuous
  set 𝒯 : Set ℝ := {T | ∃ U, SolvesUpTo p u₀ u₁ T U} with h𝒯
  obtain ⟨T₀, hT₀, hT₀mem⟩ : ∃ T > 0, T ∈ 𝒯 :=
    exists_extension hp0 h₀ h₁ hc₀ hc₁ le_rfl hM₀ (fun t ht => absurd ht.2 (not_lt.2 ht.1))
  by_cases hbdd : BddAbove 𝒯
  swap
  · refine Or.inl ⟨_, isClassicalSolution_glued subset_rfl self_mem_Ici fun t _ => ?_⟩
    rw [not_bddAbove_iff] at hbdd
    obtain ⟨T, ⟨U, hU⟩, hT⟩ := hbdd t
    exact ⟨T, U, hT, hU⟩
  refine Or.inr ?_
  set T := sSup 𝒯 with hTdef
  have hTpos : 0 < T := hT₀.trans_le (le_csSup hbdd hT₀mem)
  have hex : ∀ t < T, ∃ (T' : ℝ) (U : ℝ → E3 → ℝ), t < T' ∧ SolvesUpTo p u₀ u₁ T' U := by
    intro t ht
    obtain ⟨T', ⟨U, hU⟩, hT'⟩ := exists_lt_of_lt_csSup ⟨T₀, hT₀mem⟩ ht
    exact ⟨T', U, hT', hU⟩
  set u := glued p u₀ u₁ with hu
  have hsol : IsClassicalSolution p u₀ u₁ (Ico 0 T) u :=
    isClassicalSolution_glued (fun t ht => ht.1) ⟨le_rfl, hTpos⟩ fun t ht => hex t ht.2
  refine ⟨T, hTpos, u, hsol, ?_⟩
  -- the support stays in a fixed ball
  obtain ⟨R, hR⟩ := (hc₀.isCompact.union hc₁.isCompact).isBounded.subset_closedBall (0 : E3)
  have hz₀ : ∀ x, R < ‖x‖ → u₀ x = 0 := fun x hx => by
    by_contra hne
    have h2 := hR (Or.inl (subset_tsupport _ hne))
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    linarith
  have hz₁ : ∀ x, R < ‖x‖ → u₁ x = 0 := fun x hx => by
    by_contra hne
    have h2 := hR (Or.inr (subset_tsupport _ hne))
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    linarith
  have hsupp : ∀ t ∈ Ico 0 T, ∀ x, R + T < ‖x‖ → u t x = 0 := by
    intro t ht x hx
    obtain ⟨T', U, hT', hU⟩ := hex t ht.2
    rw [hu, glued_eq hU ⟨ht.1, hT'⟩]
    exact eq_zero_of_data_eq_zero (F := fun s => s ^ p) (contDiff_id.pow p) (zero_pow hp0) hU.smooth
      (R := R) (S := T') (fun y hy => (hU.init y).trans (hz₀ y hy))
      (fun y hy => hz₁ y hy ▸ hU.init' y) hU.eqn t ⟨ht.1, hT'.le⟩ x (by linarith [ht.2])
  -- the solution is unbounded
  have hunb : ∀ M, ∃ t ∈ Ico 0 T, ∃ x, M < |u t x| := by
    intro M
    by_contra hcon
    push Not at hcon
    obtain ⟨T', hT', hmem⟩ := exists_extension (T := T) (M := M) hp0 h₀ h₁ hc₀ hc₁ hTpos.le
      (fun x => by
        have h2 := hcon 0 ⟨le_rfl, hTpos⟩ x
        rwa [hsol.init x] at h2)
      (fun t ht => by
        obtain ⟨T', U, hT', hU⟩ := hex t ht.2
        refine ⟨U, ⟨hU.smooth, hU.init, hU.init',
          fun s hs => hU.eqn s ⟨hs.1, hs.2.trans hT'.le⟩⟩, fun s hs x => ?_⟩
        rw [← congrFun (glued_eq hU ⟨hs.1, hs.2.trans_lt hT'⟩) x]
        exact hcon s ⟨hs.1, hs.2.trans_lt ht.2⟩ x)
    exact absurd (le_csSup hbdd hmem) (not_le.2 hT')
  -- a point near which it is unbounded
  have ht₁ : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  obtain ⟨y, hy⟩ : ∃ y : E3, ∀ δ > 0, ∀ M, ∃ t ∈ Ico (T / 2) T, ∃ x,
      ‖x - y‖ ≤ T - t + δ ∧ M < |u t x| := by
    by_contra hcon
    push Not at hcon
    have hball : ∃ M, ∀ t ∈ Ico (T / 2) T, ∀ x ∈ Metric.closedBall (0 : E3) (R + T),
        |u t x| ≤ M := by
      refine (isCompact_closedBall (0 : E3) (R + T)).induction_on
        (p := fun A => ∃ M, ∀ t ∈ Ico (T / 2) T, ∀ x ∈ A, |u t x| ≤ M) ⟨0, by simp⟩ ?_ ?_ ?_
      · rintro A B hAB ⟨M, hM⟩
        exact ⟨M, fun t ht x hx => hM t ht x (hAB hx)⟩
      · rintro A B ⟨M, hM⟩ ⟨N, hN⟩
        refine ⟨max M N, fun t ht x hx => ?_⟩
        rcases hx with hx | hx
        · exact (hM t ht x hx).trans (le_max_left _ _)
        · exact (hN t ht x hx).trans (le_max_right _ _)
      · intro y _
        obtain ⟨δ, hδ, M, hM⟩ := hcon y
        refine ⟨Metric.closedBall y δ,
          mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds y hδ), M, fun t ht x hx => ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        exact hM t ht x (by linarith [ht.2])
    obtain ⟨M₁, hM₁⟩ := hball
    have hearly : IsCompact (Icc 0 (T / 2) ×ˢ Metric.closedBall (0 : E3) (R + T)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨M₂, hM₂⟩ := hearly.exists_bound_of_continuousOn
      (hsol.contDiffOn.continuousOn.mono (prod_mono
        (fun s hs => ⟨hs.1, by linarith [hs.2]⟩) (subset_univ _)))
    obtain ⟨t, ht, x, hx⟩ := hunb (max 0 (max M₁ M₂))
    have hle : |u t x| ≤ max 0 (max M₁ M₂) := by
      rcases le_or_gt ‖x‖ (R + T) with hxR | hxR
      · have hxm : x ∈ Metric.closedBall (0 : E3) (R + T) := by
          rwa [Metric.mem_closedBall, dist_zero_right]
        rcases le_or_gt t (T / 2) with h | h
        · exact (hM₂ (t, x) ⟨⟨ht.1, h⟩, hxm⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
        · exact (hM₁ t ⟨h.le, ht.2⟩ x hxm).trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [hsupp t ht x hxR, abs_zero]
        exact le_max_left _ _
    exact absurd hx (not_lt.2 hle)
  refine ⟨y, fun δ hδ c hc t₂ ht₂ => ?_⟩
  have hrate := two_sided_blowup_rate hp hp3 ht₁
    (hsol.contDiffOn.mono (prod_mono (fun s hs => ⟨hs.1.le, hs.2⟩) subset_rfl))
    (fun t ht x => hsol.equation t ⟨ht.1.le, ht.2⟩ ht.1 x) y δ (hy δ hδ) hc
    (t₂ := max t₂ (T / 2)) ⟨le_max_right _ _, max_lt ht₂.2 ht₁.2⟩
  have hsub : Ico (max t₂ (T / 2)) T ⊆ Ico t₂ T := Ico_subset_Ico_left (le_max_left _ _)
  exact ⟨hrate.1.imp fun t ht => ⟨hsub ht.1, ht.2⟩, hrate.2.imp fun t ht => ⟨hsub ht.1, ht.2⟩⟩

/-- **Global regularity follows from a one-sided bound.** Suppose that every classical solution on a
bounded interval `[0, T)` with smooth compactly supported data satisfies
`(T - t)² u ^ (p - 1) ≤ c` where `u < 0`, for some `c < 2 (p + 1) / (p - 1)²` and for `t` close to
`T`. Then all such data have global classical solutions. -/
theorem global_of_negative_part_bound (hp : Odd p) (hp3 : 3 ≤ p)
    (H : ∀ u₀ u₁ : E3 → ℝ, ContDiff ℝ ∞ u₀ → ContDiff ℝ ∞ u₁ → HasCompactSupport u₀ →
      HasCompactSupport u₁ → ∀ T > 0, ∀ u, IsClassicalSolution p u₀ u₁ (Ico 0 T) u →
        ∃ c < 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2, ∃ t₂ ∈ Ico 0 T, ∀ t ∈ Ico t₂ T, ∀ x,
          u t x < 0 → (T - t) ^ 2 * u t x ^ (p - 1) ≤ c)
    (h₀ : ContDiff ℝ ∞ u₀) (h₁ : ContDiff ℝ ∞ u₁) (hc₀ : HasCompactSupport u₀)
    (hc₁ : HasCompactSupport u₁) : ∃ u, IsClassicalSolution p u₀ u₁ (Ici 0) u := by
  refine (global_or_two_sided_blowup hp hp3 h₀ h₁ hc₀ hc₁).resolve_right ?_
  rintro ⟨T, hT, u, hu, y, hy⟩
  obtain ⟨c, hc, t₂, ht₂, hb⟩ := H u₀ u₁ h₀ h₁ hc₀ hc₁ T hT u hu
  obtain ⟨-, t, ht, x, -, hneg, hlt⟩ := hy 1 one_pos c hc t₂ ht₂
  exact absurd (hb t ht x hneg) (not_le.2 hlt)

end Main

end TruthMines.WaveCauchy
