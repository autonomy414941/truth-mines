/-
Adapted from Green24/SharpGateTri.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.GateDefs

/-!
# From the trit masses to the clipping bounds

For two triples `b ≤ u` with masses `W - x` and `W`, respectively, we
bound `wrap u b z - 2*W*z + z^2`. The interval in trit `i` extends from the
absolute difference to the sum of the lengths `u i` and `b (i+1)`.

If the minority is large we use the estimate directly. If the minority is
small and the gap is nonpositive, a sum of squares forces the total masses
`u` to be spread out. We can then enlarge `b` to `u` and use the same
estimate with `x = 0`.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples.GateClip

noncomputable section

/-- Sum of squares of the centered differences, with the second input rotated. -/
private def variation (u b : Tri) (x : ℝ) : ℝ :=
  (u 0 - b 1 - x/3)^2 + (u 1 - b 2 - x/3)^2 + (u 2 - b 0 - x/3)^2

private theorem phi_as_cut {z : ℝ} (hz : 0 ≤ z) (r s : ℝ) :
    phi r z s = (2*(r+s)*z - z^2 - (r-s)^2 + cut |r-s| (r+s) z)/4 := by
  unfold phi cut
  rw [show z-r-s = z-(r+s) by ring]
  rcases le_total r s with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (show r-z-s ≤ 0 by linarith),
      show s-r-z = -(r-s)-z by ring]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (show s-r-z ≤ 0 by linarith),
      show r-z-s = r-s-z by ring]
    ring

set_option maxHeartbeats 600000 in
/-- Complete the square in `z`; the three clipping corrections are unchanged. -/
private theorem wrap_excess {u b : Tri} {x W z : ℝ}
    (hu : tot u = W) (hb : tot b + x = W) (hz : 0 ≤ z) :
    excess (peak W x (variation u b x)) (center W x)
      |u 0 - b 1| (u 0 + b 1) |u 1 - b 2| (u 1 + b 2) |u 2 - b 0| (u 2 + b 0) z =
      wrap u b z - 2*W*z + z^2 + W*z/500000 := by
  unfold excess peak base center variation wrap
  rw [phi_as_cut hz, phi_as_cut hz, phi_as_cut hz]
  unfold tot at hu hb
  linear_combination (x/2 - 3*z/2) * hu - (x/2 + 3*z/2) * hb

private theorem endpoint_slack {u b : Tri} {W x C : ℝ} (hb : 0 ≤ u) (hbu : b ≤ u)
    (hu : tot u = W) (hv : tot b + x = W) (hW : 0 ≤ W)
    (hr : Regime W x (variation u b x) C) :
    3 * cyc u b ≤ W^2 - W^2 / 500000 := by
  have h₀ := hbu 0
  have h₁ := hbu 1
  have h₂ := hbu 2
  have hpos : 0 ≤ W^2 - 3 * cyc u u := by
    rw [← hu, cyc, tot]
    nlinarith only [sq_nonneg (u 0-u 1), sq_nonneg (u 1-u 2), sq_nonneg (u 2-u 0)]
  have fac (a c d : ℝ) (ha : a+c+d = W) (hc : 3*(a*c+c*d+d*a) > W^2 - W^2/500000) :
      W/4 ≤ a := by
    rw [← ha] at hc hW ⊢
    by_contra! h
    nlinarith only [hc, sq_nonneg (c-d), mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ a+c+d by exact hW), sq_nonneg ((a+c+d)/4-a), sq_nonneg (a+c+d)]
  rcases hr with ⟨hl, _⟩ | ⟨rfl, hs⟩
  · rcases lt_or_ge (W^2 - W^2/500000) (3 * cyc u u) with hm | hm
    · have h0 := fac (u 0) (u 1) (u 2) hu hm
      have h1 := fac (u 1) (u 2) (u 0) (by unfold tot at hu; linarith only [hu])
        (by unfold cyc at hm; linarith only [hm])
      have h2 := fac (u 2) (u 0) (u 1) (by unfold tot at hu; linarith only [hu])
        (by unfold cyc at hm; linarith only [hm])
      have hg := mul_nonneg hW (sub_nonneg.mpr hl)
      have hd : W * ((u 0-b 0) + (u 1-b 1) + (u 2-b 2)) = W*x := by
        unfold tot at hu hv
        linear_combination W * hu - W * hv
      unfold cyc at hpos ⊢
      linarith only [hpos, hd, hg, sq_nonneg W,
        mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h₁),
        mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h₂),
        mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h₀)]
    · unfold cyc at hm ⊢
      linarith only [hm, mul_le_mul_of_nonneg_left h₁ (hb 0),
        mul_le_mul_of_nonneg_left h₂ (hb 1), mul_le_mul_of_nonneg_left h₀ (hb 2)]
  · unfold tot at hu hv
    have e0 : b 0 = u 0 := by linarith only [h₀,h₁,h₂,hu,hv]
    have e1 : b 1 = u 1 := by linarith only [h₀,h₁,h₂,hu,hv]
    have e2 : b 2 = u 2 := by linarith only [h₀,h₁,h₂,hu,hv]
    unfold variation at hs
    unfold cyc
    rw [e0,e1,e2,← hu] at hs ⊢
    linarith only [hs, sq_nonneg (u 0 + u 1 + u 2)]

private theorem endpoint_caps (f : PhiFacts) {u b : Tri} {W x C : ℝ}
    (hv : tot b + x = W) (hr : Regime W x (variation u b x) C)
    (hb : 0 ≤ b) (hbu : b ≤ u) (hu : tot u = W) (hW : 0 ≤ W) :
    wrap u b 0 ≤ 0 ∧ wrap u b W ≤ W^2 - W^2/500000 := by
  have hu0 : 0 ≤ u := hb.trans hbu
  constructor
  · have h (i j : Fin 3) : phi (u i) 0 (b j) ≤ 0 := by
      simpa only [mul_zero] using f.cap12 (hu0 i) (le_refl (0 : ℝ)) (hb j)
    unfold wrap
    linarith only [h 0 1, h 1 2, h 2 0]
  · have hpair (i j : Fin 3) : phi (u i) W (b j) ≤ u i * b j := f.cap13 (hu0 i) hW (hb j)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hpair 0 1) (hpair 1 2))
      (hpair 2 0)) (show (0:ℝ) ≤ 3 by norm_num)).trans (endpoint_slack hu0 hbu hu hv hW hr)

set_option maxHeartbeats 600000 in
/-- Fix a cyclic ordering `(r,s,t)` of `u` and `(b,c,d)` of the smaller triple.
The lower endpoint of the first interval is controlled by the first centered
difference. For the upper endpoint use the difference of the other two. -/
private theorem single_of_three (he : Estimate) {W x T C : ℝ}
    (hx : 0 ≤ x) (hxW : 2*x ≤ W) (hC : 0 ≤ C) (hr : Regime W x T C)
    (r s t b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbr : b ≤ r) (hdt : d ≤ t)
    (hu : r+s+t = W) (hv : b+c+d+x = W)
    (hT : T = (r-c-x/3)^2 + (s-d-x/3)^2 + (t-b-x/3)^2) :
    Single (peak W x T) (center W x) |r-c| (r+c) W C := by
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  refine he hx hxW hT0 hC hr (abs_nonneg _) ?_ ?_ ?_
  · exact abs_le.mpr ⟨by linarith only [hb, hbr], by linarith only [hc]⟩
  · have hsum : r-c-x/3 = -((s-d-x/3) + (t-b-x/3)) := by linarith only [hu, hv]
    have hdev : 3*(r-c-x/3)^2 ≤ 2*T := by
      rw [hT, hsum]
      nlinarith only [sq_nonneg ((s-d) - (t-b))]
    have hm := mul_le_mul_of_nonneg_left (le_abs_self (r-c)) hx
    nlinarith only [hdev, hm, sq_abs (r-c)]
  · intro hs
    have hq : 0 ≤ center W x := by unfold center; linarith only [hx, hxW]
    have hdiff : 499/100*center W x - 3*(r+c) ≤ (t-b) - (s-d) := by
      unfold center
      linarith only [hu, hv, hbr, hdt, hx, hxW]
    have hsq := pow_le_pow_left₀ (by linarith only [hs, hq]) hdiff 2
    rw [hT]
    nlinarith only [hsq, sq_nonneg ((t-b-x/3) + (s-d-x/3)), sq_nonneg (r-c-x/3)]

/-- Apply both clipping estimates under either of their sufficient conditions. -/
private theorem clip_bound (f : PhiFacts) (he : Estimate) (hc : Combine)
    {u b : Tri} {W x C z : ℝ} (hb : 0 ≤ b) (hbu : b ≤ u)
    (hu : tot u = W) (hv : tot b + x = W) (hx : 0 ≤ x) (hxW : 2*x ≤ W)
    (hC : 0 ≤ C) (hr : Regime W x (variation u b x) C) (hz : 0 ≤ z) (hzW : z ≤ W) :
    wrap u b z ≤ 2*W*z - z^2 - W*z/500000 + C := by
  have h₀ := single_of_three he hx hxW hC hr (u 0) (u 1) (u 2) (b 0) (b 1) (b 2)
    (hb 0) (hb 1) (hbu 0) (hbu 2) hu hv rfl
  have h₁ := single_of_three he hx hxW hC hr (u 1) (u 2) (u 0) (b 1) (b 2) (b 0)
    (hb 1) (hb 2) (hbu 1) (hbu 0) (by unfold tot at hu; linarith only [hu])
    (by unfold tot at hv; linarith only [hv]) (by unfold variation; ac_rfl)
  have h₂ := single_of_three he hx hxW hC hr (u 2) (u 0) (u 1) (b 2) (b 0) (b 1)
    (hb 2) (hb 0) (hbu 2) (hbu 1) (by unfold tot at hu; linarith only [hu])
    (by unfold tot at hv; linarith only [hv]) (by unfold variation; ac_rfl)
  have hW := hz.trans hzW
  obtain ⟨e₀, eW⟩ := endpoint_caps f hv hr hb hbu hu hW
  have h := hc h₀ h₁ h₂
    (by rw [wrap_excess hu hv le_rfl]; nlinarith only [e₀, hC])
    (by rw [wrap_excess hu hv hW]; nlinarith only [eW, hC]) hz hzW
  rw [wrap_excess hu hv hz] at h
  linarith only [h]

set_option maxHeartbeats 600000 in
/-- With a large minority, the gap pays for the possible shortfall. The
certificate is the squared norm of `A - 2 B - R B` for centered triples. -/
private theorem large_regime {a b : Tri} {x y : ℝ}
    (ha : tot a = x) (hb : tot b = y) (h : 5*(x+y) ≤ 16*x) :
    Regime (x+y) x (variation (a+b) b x) (max 0 (gap a b x y - x*(x+y)/1000000)) := by
  refine Or.inl ⟨h, ?_⟩
  have hT : 6*pair a b - 2*x*y ≤ variation (a+b) b x := by
    have hs (i j : Fin 3) := sq_nonneg (a i - x/3 - 2*b i - b j + y)
    have hsum := add_nonneg (add_nonneg (hs 0 1) (hs 1 2)) (hs 2 0)
    simp only [← ha, ← hb, variation, pair, tot, Pi.add_apply] at hsum ⊢
    linear_combination hsum
  have hg := le_max_right (0 : ℝ) (gap a b x y - x*(x+y)/1000000)
  unfold gap at hg ⊢
  linear_combination hT + 4 * hg

/-- A weighted sum of squares, avoiding any divisions by the masses. -/
private theorem weighted_square (A B : Tri) (W x : ℝ) :
    0 ≤ (25*W^2 - 80*W*x)*(3*pair A A) - 240*W*x*pair A B +
        64*x^2*(3*pair (A+B) (A+B)) := by
  have hs (i : Fin 3) := sq_nonneg (5*W*A i - 8*x*(A i + B i))
  have hsum := add_nonneg (add_nonneg (hs 0) (hs 1)) (hs 2)
  simp only [pair, Pi.add_apply]
  linear_combination 3 * hsum

/-- A lower bound on the covariance `P` and an upper bound on the minority
variation `N` force a lower bound on the total variation `V`. -/
private theorem spread_of_covariance {W x P N V : ℝ}
    (hx : 0 < x) (hW : 0 ≤ W) (hsmall : 16*x ≤ 5*W) (hN : N ≤ 2*x^2)
    (hP : W*x - 5*x^2/2 - W*x/5000 ≤ 3*P)
    (hs : 0 ≤ (25*W^2 - 80*W*x)*N - 240*W*x*P + 64*x^2*V) :
    271*W^2 ≤ 1000*V := by
  have hm := mul_le_mul_of_nonneg_left hsmall hW
  have cn : 0 ≤ 25*W^2 - 80*W*x := by nlinarith only [hm]
  have h : (3748/125*W^2 - 40*W*x)*x^2 ≤ (64*V)*x^2 := by
    have hn := mul_le_mul_of_nonneg_left hN cn
    have hp := mul_le_mul_of_nonneg_left hP (mul_nonneg hW hx.le)
    linear_combination hs + hn + 80 * hp
  have h' := le_of_mul_le_mul_right h (sq_pos_of_pos hx)
  nlinarith only [hm, h', sq_nonneg W]

set_option maxHeartbeats 600000 in
/-- In the small-minority case with nonpositive gap we may discard the split:
`u = a+b` has enough variation for the zero-minority estimate. -/
private theorem small_regime {a b : Tri} {x y : ℝ}
    (ha : 0 ≤ a) (hta : tot a = x) (htb : tot b = y) (hx : 0 < x) (hW : 0 ≤ x+y)
    (h : 16*x ≤ 5*(x+y)) (hg : gap a b x y ≤ x*(x+y)/10000) :
    Regime (x+y) 0 (variation (a+b) (a+b) 0) (max 0 (gap a b x y - x*(x+y)/1000000)) := by
  refine Or.inr ⟨rfl, ?_⟩
  let A : Tri := fun i => a i - x/3
  let B : Tri := fun i => b i - y/3
  have hn : 3*pair A A ≤ 2*x^2 := by
    have hp := add_nonneg (add_nonneg (mul_nonneg (ha 0) (ha 1))
      (mul_nonneg (ha 1) (ha 2))) (mul_nonneg (ha 2) (ha 0))
    simp only [A, ← hta, pair, tot]
    linear_combination 6 * hp
  have hp : (x+y)*x - 5*x^2/2 - (x+y)*x/5000 ≤ 3*pair A B := by
    simp only [A, B, ← hta, ← htb, gap, pair, tot] at hg ⊢
    linear_combination 2 * hg
  have hv : variation (a+b) (a+b) 0 = 3*pair (A+B) (A+B) := by
    simp only [A, B, ← hta, ← htb, variation, pair, tot, Pi.add_apply]
    ring
  rw [hv]
  exact spread_of_covariance hx hW h hn hp (weighted_square A B (x+y) x)

private theorem wrap_mono (f : PhiFacts) {u b : Tri} {z : ℝ}
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hbu : b ≤ u) (hz : 0 ≤ z) :
    wrap u b z ≤ wrap u u z := by
  have h (i j : Fin 3) := f.mono3 (hu i) hz (hb j) (hbu j)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h 0 1) (h 1 2)) (h 2 0))
    (by norm_num)

/-- The two boundary regimes together imply `Gate`. -/
theorem from_clipping (f : PhiFacts) (he : Estimate) (hc : Combine) :
    ∀ {a b : Tri} {t y z : ℝ}, 0 ≤ a → 0 ≤ b → tot a = t → tot b = y →
    0 < t → t ≤ y → 0 ≤ z → z ≤ y → (y/2 ≤ t ∨ gap a b t y ≤ t*(t+y)/10000) →
    wrap (a+b) b z ≤ 2*(t+y)*z - z^2 - (t+y)*z/500000 +
      max 0 (gap a b t y - t*(t+y)/1000000) := by
  intro a b t y z ha hb hta htb ht hty hz hzy hsplit
  have hbu : b ≤ a+b := fun i => le_add_of_nonneg_left (ha i)
  have hu : tot (a+b) = t+y := by
    simp only [tot, Pi.add_apply] at hta htb ⊢
    linarith only [hta, htb]
  have hzW : z ≤ t+y := by linarith only [ht, hzy]
  have hC := le_max_left (0 : ℝ) (gap a b t y - t*(t+y)/1000000)
  rcases le_total (5*(t+y)) (16*t) with h | h
  · exact clip_bound f he hc hb hbu hu (x := t) (by linarith only [htb]) ht.le
      (by linarith only [hty]) hC (large_regime hta htb h) hz hzW
  · have hg := hsplit.resolve_left (by intro hy; linarith only [ht, h, hy])
    have hu0 : 0 ≤ a+b := fun i => add_nonneg (ha i) (hb i)
    refine (wrap_mono f hu0 hb hbu hz).trans ?_
    have hW := hz.trans hzW
    exact clip_bound f he hc hu0 le_rfl hu (x := 0) (by linarith only [hu]) le_rfl
      (by linarith only [hW]) hC (small_regime ha hta htb ht hW h hg) hz hzW

end

end TruthMines.Results.AffineTriples.GateClip
