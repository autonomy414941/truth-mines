module

public import TruthMines.Results.AbcCounting.DivisorSum

/-!
# Few points of a prescribed lattice have a large common divisor

Within a fixed gcd fiber, divide to get primitive triples of radical
ratio at most 30 X² gcd(g,T)/(g² T). The upper bound for primitive
triples is uniform all the way down to arbitrarily small ratios.
This is what permits a convergent summation with a power saving.
-/

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace TruthMines.Results.AbcCounting

namespace Moduli

variable {M : Moduli} {X : ℝ} {u : Signed} {g : ℕ}

private lemma ratio_algebra {x m h r d y : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hd : 0 < d) (hy : 0 < y)
    (hx : y * h ≤ x) (hb : r * m ≤ 30 * d * h ^ 3) :
    r ≤ 30 * x^2 * (d / y^2) / m * h := by
  have hw : (y * h)^2 ≤ x^2 := by gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  apply hb.trans
  calc
    _ = 30 * (y * h)^2 * (d / y^2) * h := by field_simp
    _ ≤ _ := by gcongr

lemma ratio_cap (h : M.Member X (dilate g u)) (hg : 0 < g) (hu : Solution u) :
    (peak u : ℝ) ≤ X ∧ (productRad u : ℝ) ≤
      30 * X^2 * (Nat.gcd g M.volume / (g : ℝ)^2) / M.volume * peak u := by
  have hx := h.2.1
  rw [peak_dilate, Nat.cast_mul] at hx
  have hd := Nat.gcd_pos_of_pos_left M.volume hg
  have hh := peak_pos hu
  have hm := M.positive
  exact ⟨(le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hg)).trans hx,
    ratio_algebra (by positivity) (by positivity) (by positivity) (by positivity) hx
      (by exact_mod_cast product_cost h hg hu)⟩

private lemma divide_fiber {ε C : ℝ}
    (h : ∀ X A : ℝ, 1 ≤ X → 0 < A → ∀ t : Finset Signed,
      (∀ u ∈ t, Primitive u ∧ (peak u : ℝ) ≤ X ∧ (productRad u : ℝ) ≤ A * peak u) →
      (#t : ℝ) ≤ C * X ^ ε * A)
    (hX : 1 ≤ X) (s : Finset Signed) (hs : ∀ u ∈ s, M.Member X u)
    (hg : 0 < g) :
    (#(s.filter fun u => common u = g) : ℝ) * M.volume ≤
      C * X ^ ε * (30 * X^2) * (Nat.gcd g M.volume / (g : ℝ)^2) := by
  let t := s.filter fun u => common u = g
  have hr (u) (hu : u ∈ t) : dilate g (reduce g u) = u := by
    obtain ⟨hi,he⟩ := mem_filter.mp hu
    rw [← he, recover (hs u hi).1]
  have hi : Set.InjOn (reduce g) t := fun i hn j hj he =>
    (hr _ hn).symm.trans ((congrArg (dilate g) he).trans (hr _ hj))
  have hm := M.positive
  have hd := Nat.gcd_pos_of_pos_left M.volume hg
  have hu := h X (30 * X^2 * (Nat.gcd g M.volume / (g : ℝ)^2) / M.volume) hX
    (by have := zero_lt_one.trans_le hX; positivity) (t.image (reduce g)) (by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      obtain ⟨hi',he⟩ := mem_filter.mp hu
      have hw := hs u hi'
      have hp : Primitive (reduce g u) := he ▸ primitive_reduce hw.1
      exact ⟨hp, ratio_cap (M := M) (by rwa [hr u hu]) hg hp.1⟩)
  rw [card_image_of_injOn hi, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hm),
    ← mul_assoc] at hu
  exact hu

/-- Uniform in the moduli. No asymptotic constant here depends on T. -/
theorem large_divisors {ε : ℝ} (hb : SignedBound ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : Moduli) (X Y : ℝ), 1 ≤ X → 0 ≤ Y →
    ∀ s : Finset Signed, (∀ u ∈ s, M.Member X u) → (∀ u ∈ s, Y ≤ (common u : ℝ)) →
      (#s : ℝ) * M.volume * Y ^ (1 / 4 : ℝ) ≤ K * X ^ ε * X^2 := by
  obtain ⟨C,hC,h⟩ := hb
  obtain ⟨D,hD,hd⟩ := gcd_moment
  refine ⟨30 * C * D, by positivity, ?_⟩
  intro M X Y hX hY s hs hy
  let z := s.image common
  have hg (g) (hg : g ∈ z) : 0 < g ∧ Y ≤ (g : ℝ) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    exact ⟨common_pos (hs u hu).1,hy u hu⟩
  have hm := hd M.volume M.positive M.volume_rad z (fun g hg' => (hg g hg').1)
  have he : Set.MapsTo common s z := fun _ h' => mem_image_of_mem _ h'
  rw [card_eq_sum_card_fiberwise he, Nat.cast_sum, sum_mul, sum_mul]
  have hK : 0 ≤ C * X ^ ε * (30 * X^2) := by have := zero_lt_one.trans_le hX; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left hm hK).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun g hg' => ?_
  have hi := divide_fiber h hX s hs (hg g hg').1
  refine (mul_le_mul hi (rpow_le_rpow hY (hg g hg').2 (by norm_num : (0 : ℝ) ≤ 1 / 4))
    (by positivity) (mul_nonneg hK (by positivity))).trans_eq ?_
  ring

/-- Discarding all common divisors larger than a small power of X
costs less than one sixteenth of X²/T, for every choice of moduli. -/
theorem discard {σ : ℝ} (hσ : 0 < σ) (hb : SignedBound (σ / 8)) :
    ∀ᶠ X : ℝ in atTop, ∀ (M : Moduli) (s : Finset Signed),
      (∀ u ∈ s, M.Member X u) → (∀ u ∈ s, X ^ σ < (common u : ℝ)) →
      16 * (#s : ℝ) * M.volume ≤ X^2 := by
  obtain ⟨K,_,h⟩ := large_divisors hb
  filter_upwards [eventually_ge_atTop (1:ℝ),
    power_gap (show σ / 8 < σ * (1 / 4) by linarith) (16 * K)] with X hX he M s hs hy
  have hp := zero_lt_one.trans_le hX
  have hu := h M X (X ^ σ) hX (by positivity) s hs (fun u hu => (hy u hu).le)
  rw [← rpow_mul hp.le] at hu
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp (σ * (1 / 4)))
  linarith only [hu, mul_le_mul_of_nonneg_right he.le (sq_nonneg X)]

end Moduli

end TruthMines.Results.AbcCounting
