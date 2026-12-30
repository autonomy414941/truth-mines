module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.LocalRates
public import TruthMines.Results.PadicDynamics.Support

/-!
# The support of a linear combination of shifts

A nonzero germ in a prescribed span has a representation using
only shifts whose rates at either place do not exceed its own.
At each place at least one of these bounds is attained.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K I : Type} [Field K] [NumberField K] [Sampling] [Fintype I]
  {x y : ℕ → K} {v w : Place K} {P Q : ℝ → ℝ → Prop} {r : ℝ}

def band (v w : Place K) (P : ℝ → ℝ → Prop) : Submodule K (ℕ → K) :=
  Submodule.span K {u | u ∈ shifts K ∧ P (rate v u) (rate w u)}

theorem band_le (h : ∀ a b, P a b → Q a b) : band v w P ≤ band v w Q :=
  Submodule.span_mono fun _ ht => ⟨ht.1,h _ _ ht.2⟩

theorem band_coeff : band v w P ≤ coeff K :=
  Submodule.span_mono fun _ ht => ht.1

theorem band_slow (h : ∀ a b, P a b → a < r) : band v w P ≤ slower v r :=
  Submodule.span_le.mpr fun _ ht => ⟨ht.1.1,fun _ => h _ _ ht.2⟩

theorem band_swap (h : x ∈ band v w P) : x ∈ band w v (fun a b => P b a) := h

theorem band_split (h : x ∈ band v w P) (Q : ℝ → ℝ → Prop) :
    ∃ a ∈ band v w (fun r s => P r s ∧ Q r s),
      ∃ b ∈ band v w (fun r s => P r s ∧ ¬ Q r s), a + b = x := by
  apply Submodule.mem_sup.mp
  refine Submodule.span_le.mpr ?_ h
  intro t ht
  by_cases hq : Q (rate v t) (rate w t)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨ht.1,ht.2,hq⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨ht.1,ht.2,hq⟩)

private theorem active_rate (v : Place K) {u : I → ℕ → K} {a : I → K}
    (hu : ∀ i, u i ∈ shifts K) (hi : LinearIndependent K (atScale ∘ u))
    (he : ∀ᶠ n in along, (∑ i, a i * u i n) = x n) (hx : Moderate x)
    {i : I} (ha : a i ≠ 0) : rate v (u i) ≤ rate v x := by
  by_contra! h
  let d := (rate v (u i) - rate v x) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr h)
  have hl := shift_lower_eps v hu hi a i ha (mul_pos v.weight_pos hd)
  have hr : rate v (u i) ≤ rate v x + d := by
    refine le_of_tendsto_of_tendsto (rate_limit v (hu i).1)
      ((rate_limit v hx).add (tendsto_const_nhds (x := d))) ?_
    filter_upwards [hl,he,scale_tendsto.eventually (eventually_gt_atTop 0)] with n hn he' hp
    rw [he'] at hn
    change log (v.abv (u i n)) / n ≤ log (v.abv (x n)) / n + d
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ v.weight_pos
    rw [mul_sub, ← mul_assoc, sub_le_iff_le_add']
    exact hn.2
  unfold d at hr
  linarith

theorem tighten (h : x ∈ band v w P) :
    ∃ y ∈ band v w (fun a b => P a b ∧ a ≤ rate v x ∧ b ≤ rate w x),
      atScale y = atScale x := by
  have hm := coeff_moderate (band_coeff h)
  unfold band at h
  obtain ⟨I,hI,u,a,hu,hi,he⟩ := independent_support h
  refine ⟨∑ i, a i • u i, Submodule.sum_mem _ (fun i _ => ?_), atScale_eq.mpr ?_⟩
  · by_cases ha : a i = 0
    · rw [ha,zero_smul]; exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(hu i).1,(hu i).2,
      active_rate v (fun i => (hu i).1) hi he hm ha,
      active_rate w (fun i => (hu i).1) hi he hm ha⟩)
  · filter_upwards [he] with n hn
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hn

theorem rate_attained (h : x ∈ band v w P) (hx : atScale x ≠ 0) :
    ∃ b, P (rate v x) b ∧ b ≤ rate w x := by
  obtain ⟨y,hy,he⟩ := tighten h
  by_contra! hf
  have hs : y ∈ slower v (rate v x) := by
    refine band_slow ?_ hy
    rintro a b ⟨ha,hb,hc⟩
    exact hb.lt_of_ne (by rintro rfl; exact (hf b ha).not_ge hc)
  exact (hs.2 (he.symm ▸ hx)).ne (rate_eq v he)

theorem slow_congr (hx : x ∈ slower v r) (hy : Moderate y) (he : atScale x = atScale y) :
    y ∈ slower v r :=
  ⟨hy,fun h => (rate_eq v he) ▸ hx.2 (he ▸ h)⟩

/-- At a strict gap in rates, a sum supported above the gap cannot be
exponentially small below it unless it vanishes. -/
theorem eq_zero_of_slow (h : x ∈ band v w P) (hs : x ∈ slower v r)
    (hp : ∀ a b, P a b → r ≤ a) : atScale x = 0 := by
  by_contra hx
  obtain ⟨b,hb,_⟩ := rate_attained h hx
  exact (hs.2 hx).not_ge (hp _ b hb)

end TruthMines.IndependentBases
