module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.LocalRates
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.GermBasis
public import TruthMines.Core.Analysis.ExponentialGap
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Comparing supports at two places

For an expression in independent shifts, the one-form estimate bounds
the size of each active shift by the size of the expression times an
arbitrarily small exponential loss. We use this first on the moving
approximant and then on its difference from a fixed target.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.PadicDynamics

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core Core.NumberTheory Arith Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.Analysis
open scoped Classical

variable {K I : Type} [Field K] [NumberField K] [Sampling] [Fintype I]
  {v w : Place K} {x y b c : ℕ → K}

private def span (s : Set (ℕ → K)) : Submodule K (Germ along K) :=
  Submodule.span K (atScale '' s)

omit [NumberField K] in
private theorem to_span {s : Set (ℕ → K)} (h : b ∈ Submodule.span K s) :
    atScale b ∈ span s := by
  induction h using Submodule.span_induction with
  | mem u hu => exact Submodule.subset_span (Set.mem_image_of_mem _ hu)
  | zero => rw [map_zero]; exact (span s).zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact (span s).add_mem ha hb
  | smul _ _ _ h => rw [atScale_smul]; exact (span s).smul_mem _ h

omit [NumberField K] in
private theorem decompose {s : Set (ℕ → K)} (h : atScale b ∈ span s) :
    ∃ (I : Type) (_ : Fintype I) (u : I → ℕ → K) (a : I → K),
      (∀ i, u i ∈ s) ∧ LinearIndependent K (atScale ∘ u) ∧
        ∀ᶠ n in along, (∑ i, a i * u i n) = b n := by
  obtain ⟨T,hT,hm⟩ := Submodule.mem_span_finite_of_mem_span h
  choose t ht he using fun i : T => hT i.property
  obtain ⟨U⟩ := can_trim t
  have h' : atScale b ∈ space t := by
    refine Submodule.span_mono ?_ hm
    exact fun z hz => ⟨⟨z,hz⟩,he ⟨z,hz⟩⟩
  obtain ⟨a,ha⟩ := U.write h'
  exact ⟨U.I, inferInstance, t ∘ U.idx, a, fun i => ht _, U.li, ha⟩

omit [NumberField K] in
/-- Express a germ in a span using an independent subfamily of the original generators. -/
theorem independent_support {s : Set (ℕ → K)} (h : b ∈ Submodule.span K s) :
    ∃ (I : Type) (_ : Fintype I) (u : I → ℕ → K) (a : I → K),
      (∀ i, u i ∈ s) ∧ LinearIndependent K (atScale ∘ u) ∧
        ∀ᶠ n in along, (∑ i, a i * u i n) = b n :=
  decompose (to_span h)

private theorem active_gap {u : I → ℕ → K} {a : I → K} (hu : ∀ i, u i ∈ shifts K)
    (hi : LinearIndependent K (atScale ∘ u)) (he : ∀ᶠ n in along, (∑ i, a i * u i n) = c n)
    (h : ExpGap w.abv along (x * c) y) {i : I} (ha : a i ≠ 0) :
    ExpGap w.abv along (x * u i) y := by
  obtain ⟨d,hd,h⟩ := h
  have hl := shift_lower_eps w hu hi a i ha (mul_pos w.weight_pos (half_pos hd))
  refine ⟨d/2, half_pos hd,?_⟩
  filter_upwards [h,hl,he] with n hn hl' he'
  rw [he'] at hl'
  have hu' : w.abv (u i n) ≤ exp (d/2 * n) * w.abv (c n) := by
    rw [← log_le_log_iff (w.abv.pos ((hu i).2.1 n)) (mul_pos (exp_pos _) (w.abv.pos hl'.1)),
      log_mul (exp_pos _).ne' (w.abv.pos hl'.1).ne', log_exp]
    apply le_of_mul_le_mul_left _ w.weight_pos
    rw [mul_add, ← mul_assoc, add_comm]
    exact hl'.2
  rw [Pi.mul_apply, map_mul] at hn ⊢
  refine (mul_le_mul_of_nonneg_left hu' (w.abv.nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add, show d/2 * n + -(d * n) = -(d/2 * n) by ring]

private theorem gap_from_active {u : I → ℕ → K} {a : I → K}
    (he : ∀ᶠ n in along, (∑ i, a i * u i n) = c n)
    (h : ∀ i, a i ≠ 0 → ExpGap w.abv along (x * u i) y) : ExpGap w.abv along (x * c) y := by
  have hg (i : I) : ExpGap w.abv along (a i • (x * u i)) y := by
    by_cases ha : a i = 0
    · rw [ha,zero_smul]; exact .zero
    obtain ⟨d,hd,h'⟩ := h i ha
    refine ⟨d/2,half_pos hd,?_⟩
    filter_upwards [h',(eventually_le_scale (half_pos hd) (w.abv (a i))).filter_mono along_le]
      with n hn ht
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    refine (mul_le_mul ht hn (w.abv.nonneg _) (scale_pos _ _).le).trans ?_
    rw [scale, ← mul_assoc, ← exp_add, show d/2 * n + -(d * n) = -(d/2 * n) by ring]
  refine (ExpGap.sum (s := Finset.univ) along_le (fun i _ => hg i)).congr ?_ .rfl
  filter_upwards [he] with n hn
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, ← hn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

private theorem small_support (hc : c ∈ coeff K) (hg : ExpGap w.abv along (x * c) y)
    {s : Set (ℕ → K)} (hs : ∀ t ∈ shifts K, ExpGap w.abv along (x * t) y → t ∈ s) :
    atScale c ∈ span s := by
  obtain ⟨I,hI,u,a,hu,hi,he⟩ := independent_support hc
  have he' : atScale (∑ i, a i • u i) = atScale c := by
    apply atScale_eq.mpr
    filter_upwards [he] with n hn
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hn
  rw [← he',map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases ha : a i = 0
  · rw [ha,zero_smul,map_zero]; exact (span s).zero_mem
  rw [atScale_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _
    (hs _ (hu i) (active_gap hu hi he hg ha))))

/-- A fixed coefficient cannot be approximated arbitrarily well at one
place by coefficients exhibiting an exponential gap at another place
unless it already has that gap. The rate of the gap is not prescribed. -/
theorem match_gap (hb : b ∈ coeff K) (v w : Place K) (x y : ℕ → K) :
    ∃ R : ℝ, ∀ c ∈ coeff K, Tiny v R (b - c) → ExpGap w.abv along (x * c) y →
      ExpGap w.abv along (x * b) y := by
  obtain ⟨T,hT,hm⟩ := Submodule.mem_span_finite_of_mem_span hb
  obtain ⟨H,_,hh⟩ := height_sum (x := fun t : T => t.val) (fun t => (hT t.property).1)
  let R := (H + 2) / v.weight
  refine ⟨R, fun c hc ht hg => ?_⟩
  let s := {t | t ∈ shifts K ∧ (t ∈ T ∨ ExpGap w.abv along (x * t) y)}
  have hb' : atScale b ∈ span s :=
    to_span (Submodule.span_mono (show (T : Set (ℕ → K)) ⊆ s from fun _ h => ⟨hT h,.inl h⟩) hm)
  have hc' : atScale c ∈ span s := small_support hc hg (fun _ h h' => ⟨h,.inr h'⟩)
  have h : atScale (b - c) ∈ span s := by rw [map_sub]; exact (span s).sub_mem hb' hc'
  obtain ⟨I,hI,u,a,hu,hi,he⟩ := decompose h
  have hd : ExpGap w.abv along (x * (b - c)) y := by
    refine gap_from_active he (fun i ha => ?_)
    rcases (hu i).2 with hi'|hi'
    · exfalso
      have hl := shift_lower_at v (u := u) (fun i => (hu i).1) hi a i ha
      obtain ⟨n,hl',hn,he',hh',hp⟩ := (hl.and (ht.upper.and (he.and
        (hh.and ((eventually_gt_atTop 0).filter_mono along_le))))).exists
      rw [he'] at hl'
      have hi'' : height (u i n) ≤ H * n :=
        (Finset.single_le_sum (f := fun t : T => height (t.val n))
          (fun _ _ => height_nonneg _) (Finset.mem_univ ⟨u i,hi'⟩)).trans hh'
      have hR : v.weight * R = H + 2 := mul_div_cancel₀ _ v.weight_pos.ne'
      specialize hn hl'.1
      rw [hR] at hn
      linarith only [hn, hl'.2, hi'', (TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights.localSize_height v (u i n)).1,
        (Nat.cast_pos (α := ℝ)).mpr hp]
    · exact hi'
  rw [mul_sub] at hd
  simpa only [sub_add_cancel] using hd.add hg along_le

end TruthMines.PadicDynamics
