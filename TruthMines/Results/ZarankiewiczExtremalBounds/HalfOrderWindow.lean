module

public import TruthMines.Results.ZarankiewiczExtremalBounds.BalancedWeights
public import TruthMines.Results.ZarankiewiczExtremalBounds.AbovePlane

/-!
# A half-order regularity window above the projective-plane order

For `n = q² + q + 1 + s`, the maximum weight is at most `(q+1)n` when
`2s ≤ q`. For `2s < q`, attaining this weight requires constant degree
on both sides. A shifted integer tangent also controls the gain beyond
the window.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset SignedIncidence

namespace SignedIncidence

variable {q n s E : ℕ} {a t : ℤ} {M : BinaryMatrix n}

private theorem discrete (x : ℤ) : 0 ≤ x*(x+1) := by
  rcases le_or_gt 0 x with h | h
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)

/-- On a high row take the tangent at the consecutive integers
`a-t-1, a-t`. Elsewhere take it at `-t-1, -t`. -/
private theorem tangent (ha : 0 ≤ a) (t : ℤ) (d : ℕ) (y loss F : ℤ)
    (hl : 0 ≤ loss)
    (hy : q*((d : ℤ)-(q+1)) - s + F ≤ y + loss) :
    2*a*q*up q d - (2*a*s+a*(a-2*t-1))*flag q d + 2*a*(F*flag q d) ≤
      y^2 + (2*t+1)*y + 2*a*loss + t*(t+1) := by
  by_cases hd : q+1 < d
  · have hu : up q d = (d : ℤ)-(q+1) := by unfold up; omega
    rw [hu, flag, ite_eq_left hd]
    linarith only [mul_le_mul_of_nonneg_left hy ha, discrete (y+t-a)]
  · have hu : up q d = 0 := by unfold up; omega
    rw [hu, flag, ite_eq_right hd]
    linarith only [mul_nonneg ha hl, discrete (y+t)]

private theorem lower (ha : 0 ≤ a) (t : ℤ) (hn : n = q^2+q+1+s)
    (w loss : Fin n → ℤ)
    (hl : ∀ j, 0 ≤ loss j ∧ (q : ℤ)+1-degree (transposeMatrix M) j ≤ w j + loss j) :
    2*a*q*excess M (q+1) - (2*a*s+a*(a-2*t-1))*highCount M (q+1) +
        2*a*(∑ i, holes M i * flags M q i) ≤
      (∑ i, imageVec M w i ^ 2) + (2*t+1)*(∑ i, imageVec M w i) +
        2*a*(∑ i, imageVec M loss i) + n*(t*(t+1)) := by
  have hb (i j) : 0 ≤ bit M i j := by unfold bit; split <;> omega
  have hy (i) : q*(degree M i - ((q : ℤ)+1)) - s + holes M i ≤
      imageVec M w i + imageVec M loss i := by
    have hn' : (n : ℤ) = (q : ℤ)^2+q+1+s := by exact_mod_cast hn
    rw [← deficit_image M hn', imageVec, imageVec, imageVec, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hl j).2 (hb i j)
  have hnloss (i) : 0 ≤ imageVec M loss i :=
    sum_nonneg fun j _ => mul_nonneg (hb i j) (hl j).1
  have ht := sum_le_sum (s := univ) (fun i _ =>
    tangent (q := q) (s := s) ha t (rowDeg M i) _ _ _ (hnloss i) (hy i))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_up, flags, flag, sum_boole, highCount, highRows] at ht ⊢
  linarith only [ht]

private theorem upper (hM : RectangleFree M) (ha : 0 ≤ a) (q : ℕ) (t : ℤ)
    (w loss : Fin n → ℤ) (hw : ∑ j, w j = 0)
    (hb : ∀ j, -flags (transposeMatrix M) q j ≤ w j ∧ w j ≤ a) :
    (∑ i, imageVec M w i ^ 2) + (2*t+1)*(∑ i, imageVec M w i) +
        2*a*(∑ i, imageVec M loss i) ≤
      (∑ j, cost q a t (degree (transposeMatrix M) j) (w j) (loss j)) +
        2*a*(∑ j, holes (transposeMatrix M) j * flags (transposeMatrix M) q j) := by
  have hf (j) : 0 ≤ flags (transposeMatrix M) q j := by unfold flags flag; split <;> omega
  have hnorm := norm_le hM ha w _ hw hf hb
  rw [sum_imageVec, sum_imageVec]
  have hs : (∑ j, cost q a t (degree (transposeMatrix M) j) (w j) (loss j)) =
      (∑ j, (degree (transposeMatrix M) j - 1) * w j^2) +
      (2*t+1)*(∑ j, degree (transposeMatrix M) j * w j) +
      2*a*(∑ j, degree (transposeMatrix M) j * loss j) := by
    simp only [cost, mul_assoc, sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw,
      mul_zero, sub_zero]
  rw [hs]
  linarith only [hnorm]

private theorem weighted_side (hM : RectangleFree M) (hn : n = q^2+q+1+s)
    (hw : (q+1)*n + E ≤ totalOnes M)
    (ha : (q : ℤ) ≤ 2*a) (ha' : 2*a ≤ (q : ℤ)+1)
    (ht : 0 ≤ t) (ht' : 2*t+2 ≤ a) :
    let T := transposeMatrix M
    2*a*q*excess M (q+1) - (2*a*s+a*(a-2*t-1))*highCount M (q+1) +
        2*a*(∑ i, holes M i * flags M q i) + price q a t*E ≤
      2*a*q*excess T (q+1) + (q-2*t-(2*a*q-price q a t))*highCount T (q+1) +
        2*a*(∑ j, holes T j * flags T q j) + n*(t*(t+1)) := by
  have hw' : (q+1)*n + E ≤ totalOnes (transposeMatrix M) := by rwa [totalOnes_transposeMatrix]
  obtain ⟨w, loss, hsum, hb, hl, hc⟩ := balanced _ ha ha' ht ht' hw'
  have ha0 : 0 ≤ a := by omega
  dsimp only
  linarith only [lower ha0 t hn w loss hl, upper hM ha0 q t w loss hsum hb, hc]

/-- Signed incidence bound with a free integer shift. Adding the two sides
cancels the unjoined pairs and the excesses exactly. -/
theorem gain (hM : RectangleFree M) (hn : n = q^2+q+1+s)
    (hw : (q+1)*n + E ≤ totalOnes M)
    (ha : (q : ℤ) ≤ 2*a) (ha' : 2*a ≤ (q : ℤ)+1)
    (ht : 0 ≤ t) (ht' : 2*t+2 ≤ a) :
    (a*(q-2*(s : ℤ))+(2*a+q+1)*t-t^2) *
        ((highCount M (q+1) : ℤ) + highCount (transposeMatrix M) (q+1)) +
      2*price q a t*E ≤ 2*n*(t*(t+1)) := by
  have hw' : (q+1)*n + E ≤ totalOnes (transposeMatrix M) := by rwa [totalOnes_transposeMatrix]
  have hr := weighted_side hM hn hw ha ha' ht ht'
  have hc := weighted_side (transposeMatrix_rectangleFree hM) hn hw' ha ha' ht ht'
  dsimp only at hr hc
  rw [show transposeMatrix (transposeMatrix M) = M from rfl] at hc
  unfold price at hr hc ⊢
  linarith only [hr, hc]

end SignedIncidence

variable {n q s : ℕ}

/-- An explicit family of bounds, also applicable beyond the regularity window.
Choose the smallest admissible shift `t` for the strongest bound. -/
theorem zarankiewicz_shifted {a t : ℕ} (hn : n = q^2+q+1+s)
    (ha : q ≤ 2*a) (ha' : 2*a ≤ q+1) (ht : 2*t+2 ≤ a)
    (hs : 2*a*s+t^2 ≤ a*q+(2*a+q+1)*t) :
    ZarankiewiczRectangleFreeUpper n
      ((q+1)*n + n*(t*(t+1)) / ((a-1-t)*(q-a-t))) := by
  intro M hM
  by_cases hw : totalOnes M ≤ (q+1)*n
  · exact hw.trans (Nat.le_add_right _ _)
  let E := totalOnes M - (q+1)*n
  have he : (q+1)*n + E ≤ totalOnes M := Nat.add_sub_of_le (le_of_not_ge hw) |>.le
  have hg := gain hM hn he (a := a) (t := t) (by omega) (by omega) (by omega) (by omega)
  have hc : 0 ≤ (a : ℤ)*(q-2*(s : ℤ))+(2*(a : ℤ)+q+1)*t-(t : ℤ)^2 := by
    zify at hs
    linarith only [hs]
  have hu : price q a t * E ≤ (n : ℤ)*(t*(t+1 : ℤ)) := by
    have hz : 0 ≤ (highCount M (q+1) : ℤ) + highCount (transposeMatrix M) (q+1) := by omega
    linarith only [hg, mul_nonneg hc hz]
  apply Nat.sub_le_iff_le_add'.mp
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega : 0 < a-1-t)
    (by omega : 0 < q-a-t))).mpr
  rw [mul_comm]
  unfold price at hu
  change _ * E ≤ _
  zify [show 1 ≤ a by omega, show t ≤ a-1 by omega, show a ≤ q by omega,
    show t ≤ q-a by omega]
  exact hu

/-- At most the regular weight through half the order of the plane.
The integer `q ≥ 3` need not be a prime power. -/
theorem zarankiewicz_half_window (hq : 3 ≤ q) (hs : 2*s ≤ q)
    (hn : n = q^2+q+1+s) : ZarankiewiczRectangleFreeUpper n ((q+1)*n) := by
  let a := (q+1)/2
  have hv : 2*a*s+0^2 ≤ a*q+(2*a+q+1)*0 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left a hs
  simpa using zarankiewicz_shifted hn (by omega) (by omega) (by omega) hv

/-- Strictly inside the half window, the only way to reach the bound is
to be regular on both sides. -/
theorem regular_half_window {M : BinaryMatrix n} (hq : 3 ≤ q) (hs : 2*s < q)
    (hn : n = q^2+q+1+s) (hM : RectangleFree M) (hw : (q+1)*n ≤ totalOnes M) :
    (∀ i, rowDeg M i = q+1) ∧ (∀ j, colDeg M j = q+1) := by
  let a : ℤ := ((q : ℤ)+1)/2
  have hg := gain hM hn (E := 0) hw (a := a) (t := 0)
    (by omega) (by omega) (by omega) (by omega)
  simp only [Int.natCast_zero, mul_zero, zero_mul, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, add_zero, sub_zero] at hg
  have hp : 0 < a*((q : ℤ)-2*s) := mul_pos (by omega) (by omega)
  have he : (highCount M (q+1) : ℤ) + highCount (transposeMatrix M) (q+1) ≤ 0 := by
    apply le_of_mul_le_mul_left _ hp
    rwa [mul_zero]
  have hr : excess M (q+1) = 0 := by
    by_contra! h
    have := highCount_pos_of_excess_pos M _ (Nat.pos_of_ne_zero h)
    omega
  have hc : excess (transposeMatrix M) (q+1) = 0 := by
    by_contra! h
    have := highCount_pos_of_excess_pos (transposeMatrix M) _ (Nat.pos_of_ne_zero h)
    omega
  exact ⟨rows_constant_of_no_excess hw hr,
    rows_constant_of_no_excess (M := transposeMatrix M) (by rwa [totalOnes_transposeMatrix]) hc⟩

/-- The order-33 reduction. The finite nonexistence premise is checked
separately by the leave-cycle verifier. -/
theorem zarankiewicz_33_of_no_configuration
    (h : ∀ M : BinaryMatrix 33, RectangleFree M →
      (∀ i, rowDeg M i = 6) → (∀ j, colDeg M j = 6) → False) :
    ZarankiewiczRectangleFreeUpper 33 197 := by
  intro M hM
  by_contra! hbig
  obtain ⟨hr, hc⟩ := regular_half_window (q := 5) (s := 2)
    (by decide) (by decide) (by decide) hM hbig
  exact h M hM hr hc

end TruthMines.Results.ZarankiewiczExtremalBounds
