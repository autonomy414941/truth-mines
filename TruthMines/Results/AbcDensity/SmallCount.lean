module

public import TruthMines.Results.AbcDensity.SmallRadicals

/-!
# A negligible cost for three radicals of small product

After a second extraction the height available for the tilted sum
is only δ log X. We can make its secondary coefficient as small
as required by decreasing δ.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {X z δ r : ℝ}

lemma small_card (δ : ℝ) (hx : 1 ≤ X) (hl : 1 < log X) (hz : 0 < z)
    (hs : tilt z (log X) ≤ 1) :
    (#(small X δ):ℝ) ≤ estimate 1 (δ*z) X * (total (tilt z (log X)) ⌊X⌋₊)^3 *
      (1+log X)^3 := by
  let f (u : RawTriple) := (repeats u,rests u)
  let Y := estimate 1 (δ*z) X
  let σ := tilt z (log X)
  let F (p : RawTriple × RawTriple) := Y * prod3 (mass σ) p.1 * prod3 reciprocal p.2
  let Q := cube ⌊X⌋₊
  have hx₀ := zero_lt_one.trans_le hx
  have hY : 0 < Y := estimate_pos _ _ hx₀
  have hf : (small X δ).image f ⊆ Q ×ˢ Q := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (cube_repeat (mem_filter.mp hu).1)
  have hi : Set.InjOn f (small X δ) :=
    (pair_injective ⌊X⌋₊).mono (coe_subset.mpr (filter_subset _ _))
  have hn (p : RawTriple × RawTriple) : 0 ≤ F p :=
    mul_nonneg (mul_nonneg hY.le (prod3_nonneg (mass_nonneg _) _))
      (prod3_nonneg (fun _ => by unfold reciprocal; positivity) _)
  calc
    _ = ∑ _u ∈ small X δ, (1:ℝ) := by simp
    _ ≤ ∑ u ∈ small X δ, F (f u) := sum_le_sum (fun _ hu => small_tilt hx₀ hl hz hs hu)
    _ = ∑ p ∈ (small X δ).image f, F p := (sum_image hi).symm
    _ ≤ ∑ p ∈ Q ×ˢ Q, F p := sum_le_sum_of_subset_of_nonneg hf (fun p _ _ => hn p)
    _ = Y * (total σ ⌊X⌋₊)^3 * ∑ u ∈ Q, prod3 reciprocal u := by
      simp only [sum_product,F,← mul_sum,← sum_mul,Q,prod3_sum,total]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_cube hx)
      (mul_nonneg hY.le (pow_nonneg (total_nonneg ..) _))

theorem small_cutoff (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ X in atTop, (#(small X δ):ℝ) < estimate 1 r X := by
  let z := 12/r
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨δ,hδ,hd⟩ := exists_between (lt_min zero_lt_one (by positivity : 0 < r/(4*z)))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
  rw [lt_div_iff₀ (by positivity)] at hd₂
  have he : 2/z = r/6 := by unfold z; field_simp; ring
  have hs : δ*z + 2/z + 2/z + 2/z < 3*r/4 := by rw [he]; linarith
  refine ⟨δ,hδ,hd₁,?_⟩
  filter_upwards [total_bound 1 hz hz hz hs,absorb 1 (by linarith : 3*r/4 < r)
    (by norm_num : (0:ℝ) < 8) 3,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1,tendsto_log_atTop.eventually (tilt_le z)]
      with X hu hh hx hl ht
  have hm := hu ⌊X⌋₊
  have hp := estimate_pos 1 (3*r/4) (zero_lt_one.trans_le hx)
  refine (small_card δ hx hl hz ht).trans_lt (lt_of_le_of_lt ?_ hh)
  have hg := pow_le_pow_left₀ (by linarith : 0 ≤ 1+log X)
    (by linarith : 1+log X ≤ 2*log X) 3
  convert mul_le_mul hm hg (by positivity) hp.le using 1 <;> ring

end TruthMines.Results.AbcDensity
