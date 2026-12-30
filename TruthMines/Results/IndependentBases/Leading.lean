module

public import TruthMines.Results.IndependentBases.Spectrum

/-!
# A common pair of rates in two close expressions

Matching up to rate r forces a common leading pair unless both
expressions are already below r. First strip terms of strictly smaller
rate at the first place. The two leading parts must agree exactly on
germs, so their rates at the second place agree as well.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Sampling]
  {x y : ℕ → K} {v w : Place K} {P Q : ℝ → ℝ → Prop} {r s : ℝ}

theorem slower_mono (h : r ≤ s) : slower v r ≤ slower v s :=
  fun _ hx => ⟨hx.1,fun hn => (hx.2 hn).trans_le h⟩

theorem leading_part (h : x ∈ band v w P) (hs : atScale x ≠ 0 → rate v x ≤ s) :
    ∃ a ∈ band v w (fun u b => P u b ∧ u = s), x - a ∈ slower v s := by
  by_cases hx : atScale x = 0
  · refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [sub_zero]
    exact ⟨coeff_moderate (band_coeff h),fun hn => (hn hx).elim⟩
  obtain ⟨z,hz,he⟩ := tighten h
  obtain ⟨a,ha,b,hb,h'⟩ := band_split hz (fun u _ => u = s)
  refine ⟨a, band_le (fun _ _ hp => ⟨hp.1.1,hp.2⟩) ha,?_⟩
  have hb' : b ∈ slower v s :=
    band_slow (fun _ _ hp => ((hp.1.2.1).trans (hs hx)).lt_of_ne hp.2) hb
  refine slow_congr hb' (coeff_moderate ((coeff K).sub_mem (band_coeff h) (band_coeff ha))) ?_
  rw [← h'] at he
  rw [map_sub,← he,map_add,add_sub_cancel_left]

private theorem find_equal (hx : x ∈ band v w (fun a b => P a b ∧ a = s))
    (hy : y ∈ band v w (fun a b => Q a b ∧ a = s))
    (he : x - y ∈ slower v s) (hn : atScale x ≠ 0) :
    ∃ b, P s b ∧ Q s b := by
  have ht : x - y ∈ band v w (fun a _ => a = s) :=
    Submodule.sub_mem _ (band_le (fun _ _ hp => hp.2) hx) (band_le (fun _ _ hp => hp.2) hy)
  have he' : atScale x = atScale y := by
    have hh := eq_zero_of_slow ht he (fun _ _ hp => hp.ge)
    rwa [map_sub, sub_eq_zero] at hh
  obtain ⟨a,⟨ha,rfl⟩,_⟩ := rate_attained (band_swap hx) hn
  obtain ⟨b,⟨hb,rfl⟩,_⟩ := rate_attained (band_swap hy) (he' ▸ hn)
  exact ⟨_,ha,by rwa [rate_eq w he']⟩

theorem common_pair (hx : x ∈ band v w P) (hy : y ∈ band v w Q)
    (he : x - y ∈ slower v r) (hn : x ∉ slower v r) :
    ∃ a b, r ≤ a ∧ P a b ∧ Q a b := by
  have hm := coeff_moderate (band_coeff hx)
  have hx' : atScale x ≠ 0 := fun h => hn ⟨hm,fun h' => (h' h).elim⟩
  have hr : r ≤ rate v x := le_of_not_gt fun h => hn ⟨hm,fun _ => h⟩
  have he' := slower_mono hr he
  have hy' : atScale y ≠ 0 → rate v y ≤ rate v x := by
    intro hy'
    by_contra! h
    have hh : x ∈ slower v (rate v y) := ⟨hm,fun _ => h⟩
    have hh' := Submodule.sub_mem _ hh (slower_mono h.le he')
    rw [sub_sub_cancel] at hh'
    exact (hh'.2 hy').false
  obtain ⟨a,ha,ha'⟩ := leading_part hx (s := rate v x) (fun _ => le_rfl)
  obtain ⟨b,hb,hb'⟩ := leading_part hy hy'
  have ha'' : atScale a ≠ 0 := by
    intro h
    have hz : atScale (x - a) ≠ 0 := by rwa [map_sub,h,sub_zero]
    have hr' := ha'.2 hz
    rw [rate_eq v (show atScale (x - a) = atScale x by rw [map_sub,h,sub_zero])] at hr'
    exact hr'.false
  have hh : a - b ∈ slower v (rate v x) := by
    rw [show a - b = (x - y) - (x - a) + (y - b) by abel]
    exact Submodule.add_mem _ (Submodule.sub_mem _ he' ha') hb'
  obtain ⟨t,ht,ht'⟩ := find_equal ha hb hh ha''
  exact ⟨_,t,hr,ht,ht'⟩

/-- If the two regions have no common point below s, the low-rate part
of the first expression can be discarded to the full input precision. -/
theorem discard (h : ∀ a b, P a b → Q a b → s ≤ a)
    (hy : y ∈ band v w Q) (he : x - y ∈ slower v r) (hr : r ≤ s)
    {t : ℕ → K} (ht : t ∈ band v w (fun a b => P a b ∧ s ≤ a))
    (hl : x - t ∈ band v w (fun a b => P a b ∧ ¬ s ≤ a)) : x - t ∈ slower v r := by
  obtain ⟨u,hu,z,hz,rfl⟩ := band_split hy (fun a _ => s ≤ a)
  have hsl := band_slow (fun _ _ hp => lt_of_not_ge hp.2) hl
  have hsz := band_slow (fun _ _ hp => lt_of_not_ge hp.2) hz
  have htu : t - u ∈ slower v s := by
    rw [show t - u = x - (u + z) - (x - t) + z by abel]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (slower_mono hr he) hsl) hsz
  have hh : t - u ∈ band v w (fun a _ => s ≤ a) :=
    Submodule.sub_mem _ (band_le (fun _ _ hp => hp.2) ht) (band_le (fun _ _ hp => hp.2) hu)
  have heq := eq_zero_of_slow hh htu (fun _ _ hp => hp)
  have hh' : (x - t) - z ∈ slower v r := by
    rw [show x - t - z = (x - (u + z)) - (t - u) by abel]
    exact Submodule.sub_mem _ he ⟨coeff_moderate (band_coeff hh),fun hn => (hn heq).elim⟩
  by_contra hn
  obtain ⟨a,b,_,hp,hq⟩ := common_pair hl hz hh' hn
  exact hp.2 (h a b hp.1 hq.1)

end TruthMines.IndependentBases
