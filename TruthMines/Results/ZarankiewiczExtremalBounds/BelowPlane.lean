module

public import TruthMines.Results.ZarankiewiczExtremalBounds.IncidenceBounds

/-!
# Four below the projective-plane order

The upper bound in Conjecture 5 of Dybizbański, Dzido and Radziszowski
(arXiv:1303.5475) holds for every integer `k ≥ 2`. For `k ≥ 12` we locate
the number of high rows within six of `E = k² - 3k + 3` by a second moment
bound and then add a mixed-moment inequality to its transpose. For the
smaller orders we use the same incidence counts in finite certificates.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset

namespace BelowPlane

variable {n k E : ℕ} {M : BinaryMatrix n}

/-- Cauchy's inequality on the incidence counts with the pair capacity inserted. -/
private theorem moment (hM : RectangleFree M) :
    let h := highCount M k
    let P := excess M k
    (k*h + P)^2 ≤ n*(h^2 + (k-1)*h + P) := by
  let t := k*highCount M k + excess M k
  have hc (x : ℕ) : 2*n*t*x ≤ n^2*x^2 + t^2 := by
    zify
    linarith only [sq_nonneg ((n : ℤ)*x - t)]
  have hs := sum_le_sum (s := univ) (fun c _ => hc (highInc M k c))
  rw [← mul_sum, sum_highInc, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin] at hs
  simp at hs
  dsimp only [t] at hs ⊢
  by_cases hn : n = 0
  · subst n
    simp [highCount, highRows, excess]
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  linarith only [hs, Nat.mul_le_mul_left (n^2) (highInc_squares k hM)]

/-- The contribution `x(k-d)` from a low column is at most `(k-1)(k-d)`. -/
private theorem load (hM : RectangleFree M)
    (hw : k*n + E ≤ totalOnes M) :
    let h := highCount M k
    let P := excess M k
    let Q := excess (transposeMatrix M) k
    k*(k*h+P) + (k-1)*E ≤ (n-1)*h + (k*h+P) + (k-1)*Q := by
  have hl (x d : ℕ) (hx : x ≤ d) : k*x ≤ x*d + (k-1)*(k-d) := by
    by_cases hd : d < k
    · have he := Nat.mul_le_mul_right (k-d) (show x ≤ k-1 by omega)
      zify [hd.le] at he ⊢
      linarith only [he]
    · rw [mul_comm k]
      exact le_add_right (Nat.mul_le_mul_left _ (le_of_not_gt hd))
  have hs := sum_le_sum (s := univ) (fun c _ => hl _ _ (highInc_le M k c))
  have hd : (∑ c, (k - colDeg M c)) = deficit (transposeMatrix M) k := rfl
  rw [← mul_sum, sum_highInc, sum_add_distrib, ← mul_sum, hd] at hs
  have he := excess_balance (transposeMatrix M) k
  rw [totalOnes_transposeMatrix] at he
  have hb : E + deficit (transposeMatrix M) k ≤ excess (transposeMatrix M) k := by omega
  dsimp only
  linarith only [hs, highInc_load k hM, Nat.mul_le_mul_left (k-1) hb]

/-- Use the tangent at `k-3` on high columns and at `k-2` elsewhere. -/
private theorem mixed_column (hk : 3 ≤ k) (x d : ℕ) (hx : x ≤ d) :
    (2*(k-2)+2*k)*x + 2*(k-2)*(if k < d then 1 else 0) ≤
      x*(x-1) + (k-2)*(k-1) + 2*(k-1)*(k-d) + 2*(x*d) := by
  split
  next hd =>
    have ht := two_mul_tangent_le x (k-3)
    have hl := Nat.mul_le_mul_left x hd
    rw [Nat.sub_eq_zero_of_le hd.le]
    zify [hk, show 2 ≤ k by omega, show 1 ≤ k by omega] at ht hl ⊢
    linarith only [ht, hl]
  next hd =>
    have ht := two_mul_tangent_le x (k-2)
    have hl : x*(k-d) ≤ (k-1)*(k-d) := by
      by_cases he : k = d
      · simp [he]
      exact Nat.mul_le_mul_right _ (by omega)
    zify [show 2 ≤ k by omega, show 1 ≤ k by omega, show d ≤ k by omega] at ht hl ⊢
    linarith only [ht, hl]

private theorem mixed (hM : RectangleFree M) (hk : 3 ≤ k)
    (hw : k*n + E ≤ totalOnes M) :
    let h := highCount M k
    let j := highCount (transposeMatrix M) k
    let P := excess M k
    let Q := excess (transposeMatrix M) k
    (2*(k-2)+2*k)*(k*h+P) + 2*(k-2)*j + 2*(k-1)*E + (k*h+P) ≤
      h^2 + (k-1)*h + P + (k-2)*(k-1)*n + 2*(k-1)*Q + 2*((n-1)*h + (k*h+P)) := by
  have hs := sum_le_sum (s := univ) (fun c _ => mixed_column hk _ _ (highInc_le M k c))
  have hd : (∑ c, (k - colDeg M c)) = deficit (transposeMatrix M) k := rfl
  simp only [sum_add_distrib, ← mul_sum, sum_highInc, sum_high_columns, sum_const,
    card_univ, Fintype.card_fin, hd] at hs
  simp at hs
  have he := excess_balance (transposeMatrix M) k
  rw [totalOnes_transposeMatrix] at he
  have hb : E + deficit (transposeMatrix M) k ≤ excess (transposeMatrix M) k := by omega
  dsimp only
  have hh : highCount M k * (highCount M k - 1) + highCount M k = highCount M k ^ 2 := by
    cases highCount M k <;> simp
    ring
  have hl := Nat.mul_le_mul_left (2*(k-1)) hb
  have hp := highInc_pairs k hM
  have hload := highInc_load k hM
  zify [show 1 ≤ k by omega] at hs hh hl hp hload ⊢
  linarith only [hs, hh, hp, hload, hl]

/-- We can decrease the excess in the moment bound while the incidence
count stays on the increasing side of the parabola. -/
private theorem lower_moment {k n P h a : ℤ}
    (hm : (k*h+P)^2 ≤ n*(h^2+(k-1)*h+P)) (ha : a ≤ P) (ht : n ≤ 2*(k*h+a)) :
    (k*h+a)^2 ≤ n*(h^2+(k-1)*h+a) := by
  linarith only [hm, mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ 2*k*h + a + P - n by linarith)]

private theorem excess_cap {k n P h : ℤ} (hk : 12 ≤ k) (hn : n = k^2+k-3)
    (hh : 0 ≤ h) (hh' : h ≤ n) (hm : (k*h+P)^2 ≤ n*(h^2+(k-1)*h+P)) :
    P ≤ n := by
  by_contra! hgt
  have hn' : 0 < n := by nlinarith
  have ht : 0 < 2*k*h+P := by nlinarith
  have hv : 0 ≤ (k+1)*n-(k-3)*h := by nlinarith
  have hu := mul_nonneg hh hv
  rw [hn] at hm hu
  have hd := mul_pos (sub_pos.mpr hgt) ht
  rw [hn] at hd
  linarith only [hm, hu, hd]

/-- The load inequality first gives `h ≥ E/4`. Cauchy's inequality then
puts `h` in the short interval `[E-6,E+5]`. -/
private theorem concentration {k n E h P Q : ℤ} (hk : 12 ≤ k)
    (hn : n = k^2+k-3) (he : E = k^2-3*k+3)
    (hh : 0 ≤ h) (hp : h ≤ P) (hw : E ≤ P) (hq : Q ≤ n)
    (hm : (k*h+P)^2 ≤ n*(h^2+(k-1)*h+P))
    (hl : k*(k*h+P) + (k-1)*E ≤ (n-1)*h + (k*h+P) + (k-1)*Q) :
    E - 6 ≤ h ∧ h ≤ E + 5 := by
  have hpos : 0 < E := by nlinarith
  have hlarge : 2*n ≤ 3*E := by nlinarith
  have hbase : n ≤ 2*E := by omega
  have hweak : E ≤ 4*h := by
    have hu := mul_le_mul_of_nonneg_left hw (show 0 ≤ k-1 by omega)
    have hv := mul_le_mul_of_nonneg_left hq (show 0 ≤ k-1 by omega)
    have hd := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ k-1 by omega)
    rw [hn] at hl hv hd
    by_contra! hsmall
    linarith only [hl, hu, hv, hd, hh, mul_pos (show 0 < k-1 by omega)
      (show 0 < E-4*h by omega)]
  constructor
  · have hc := lower_moment hm hw (by nlinarith)
    by_contra! ht
    let r := E - h
    have hr : 7 ≤ r := by unfold r; omega
    have hr' : 4*r ≤ 3*E := by unfold r; omega
    have hcub := pow_nonneg (show 0 ≤ k-12 by omega) 3
    have hsq := sq_nonneg (k-12)
    have hz : 0 < k^3-12*k^2-5*k+78 := by linarith only [hk, hcub, hsq]
    have hcoef : 0 ≤ k^3-6*k^2+14*k-15-(k-3)*(r+7) := by
      have hu := mul_le_mul_of_nonneg_left hr' (show 0 ≤ k-3 by omega)
      rw [he] at hu
      linarith only [hu, hk, hcub, hsq]
    have hv := mul_nonneg (sub_nonneg.mpr hr) hcoef
    dsimp only [r] at hv
    rw [hn, he] at hc
    rw [he] at hv
    linarith only [hc, hz, hv]
  · have hc := lower_moment hm hp (by nlinarith)
    rw [hn] at hc
    by_contra! ht
    have hu := mul_le_mul_of_nonneg_left (show E+6 ≤ h by omega) (show 0 ≤ k+4 by omega)
    rw [he] at hu
    have hv := mul_pos (show 0 < h by omega) (show 0 < (k+4)*h-(k^2+k-3)*k by linarith only [hu])
    linarith only [hc, hv]

/-- If the weight reached `kn+E`, the expression `(k-1)P-(k-2)h`
would be strictly smaller on the row side than on the column side. -/
private theorem compare_sides (hk : 12 ≤ k) (hn : n+3 = k^2+k) (he : E+3*k = k^2+3)
    (hM : RectangleFree M) (hw : k*n + E ≤ totalOnes M) :
    (k-1)*excess M k + (k-2)*highCount (transposeMatrix M) k <
      (k-1)*excess (transposeMatrix M) k + (k-2)*highCount M k := by
  have hm := moment (k := k) hM
  have hm' := moment (k := k) (transposeMatrix_rectangleFree hM)
  have hc := mixed hM (by omega) hw
  have hl := load hM hw
  have hw' : E ≤ excess M k := by have := excess_balance M k; omega
  have hp := highCount_le_excess M k
  have hh := Nat.zero_le (highCount M k)
  have hj := Nat.zero_le (highCount (transposeMatrix M) k)
  have hj' := highCount_le (transposeMatrix M) k
  dsimp only at hm hm' hc hl
  have hn' : 1 ≤ n := by omega
  zify [hn', show 1 ≤ k by omega, show 2 ≤ k by omega] at hm hm' hc hl hw' hp hh hj hj' hn he hk ⊢
  have hnz : (n : ℤ) = (k : ℤ)^2+(k : ℤ)-3 := by linarith only [hn]
  have hez : (E : ℤ) = (k : ℤ)^2-3*k+3 := by linarith only [he]
  have hq := excess_cap hk hnz hj hj' hm'
  obtain ⟨hlow, hhigh⟩ := concentration hk hnz hez hh hp hw' hq hm hl
  have ht := mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hhigh)
  have hu := mul_nonneg (show 0 ≤ 2*(k : ℤ)-4 by omega) (sub_nonneg.mpr hw')
  rw [hnz, hez] at hc
  rw [hez] at hu ht
  linarith only [hc, hu, ht, hk]

theorem upper_of_12_le (hk : 12 ≤ k) (hn : n+3 = k^2+k) (he : E+3*k = k^2+3) :
    ZarankiewiczRectangleFreeUpper n (k*n + E - 1) := by
  intro M hM
  by_contra! h
  have hw : k*n + E ≤ totalOnes M := by omega
  have hr := compare_sides hk hn he hM hw
  have hc := compare_sides hk hn he (transposeMatrix_rectangleFree hM)
    (by rwa [totalOnes_transposeMatrix])
  exact (not_lt_of_ge hr.le) hc

end BelowPlane

/-- The upper bound from Dybizbański, Dzido and Radziszowski, Conjecture 5,
including non-prime-power orders. The prime-power lower bound is their Theorem 2. -/
theorem zarankiewicz_4_below_plane (k : ℕ) (hk : 2 ≤ k) :
    ZarankiewiczRectangleFreeUpper (k^2+k-3) (k^3+2*k^2-6*k+2) := by
  by_cases hlarge : 12 ≤ k
  · have hn : k^2+k-3+3 = k^2+k := Nat.sub_add_cancel (by omega)
    have he : k^2+3-3*k+3*k = k^2+3 := Nat.sub_add_cancel (by nlinarith)
    have ht : k^3+2*k^2-6*k+2 = k*(k^2+k-3)+(k^2+3-3*k)-1 := by
      have hh := congrArg (k * ·) hn
      have hv : k^3+2*k^2+3 = k*(k^2+k-3)+(k^2+3-3*k)+6*k := by linarith only [hh, he]
      have : 6*k ≤ k^3+2*k^2 := by nlinarith [Nat.zero_le (k^3)]
      omega
    rw [ht]
    exact BelowPlane.upper_of_12_le hlarge hn he
  have hc : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact IncidenceCut.upper (n := 3) (k := 2) (E := 1) (by decide) (by decide)
      [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
       ⟨0, 1, 0, 0, 1, 0, 0, 1⟩] rfl
  · exact IncidenceCut.upper (n := 9) (k := 3) (E := 3) (by decide) (by decide)
      [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
       ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
       ⟨0, 1, 1, 0, 1, 0, 0, 6⟩,
       ⟨1, 1, 1, 1, 1, 1, 0, 2⟩,
       ⟨2, 1, 1, 2, 2, 1, 0, 3⟩] rfl
  · exact IncidenceCut.upper (n := 17) (k := 4) (E := 7) (by decide) (by decide)
      [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
       ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
       ⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
       ⟨2, 2, 3, 2, 2, 2, 0, 28⟩,
       ⟨2, 1, 1, 2, 2, 1, 0, 16⟩,
       ⟨3, 1, 1, 4, 2, 2, 0, 4⟩,
       ⟨3, 1, 1, 4, 2, 2, 0, 0⟩] rfl
  · exact IncidenceCut.upper (n := 27) (k := 5) (E := 13) (by decide) (by decide)
      [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
       ⟨4, 0, 1, 6, 0, 0, 0, 0⟩,
       ⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
       ⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
       ⟨12, 12, 9, 12, 22, 12, 0, 614⟩,
       ⟨4, 2, 1, 6, 6, 4, 0, 72⟩,
       ⟨4, 1, 1, 6, 3, 2, 0, 23⟩,
       ⟨5, 1, 1, 9, 3, 3, 0, 3⟩] rfl
  · exact zarankiewicz_39_incidence
  · exact IncidenceCut.upper (n := 53) (k := 7) (E := 31) (by decide) (by decide)
      [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
       ⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
       ⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
       ⟨12, 0, 1, 42, 0, 0, 0, 0⟩,
       ⟨6, 1, 3, 6, 2, 1, 0, 183⟩,
       ⟨5, 2, 1, 9, 8, 5, 0, 259⟩,
       ⟨8, 1, 1, 20, 5, 4, 0, 55⟩,
       ⟨9, 1, 1, 25, 5, 5, 0, 10⟩,
       ⟨9, 1, 1, 25, 5, 5, 0, 0⟩] rfl
  · exact IncidenceCut.upper (n := 69) (k := 8) (E := 43) (by decide) (by decide)
      [⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
       ⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
       ⟨10, 0, 1, 30, 0, 0, 0, 0⟩,
       ⟨12, 0, 1, 42, 0, 0, 0, 0⟩,
       ⟨14, 0, 1, 56, 0, 0, 0, 0⟩,
       ⟨10, 1, 5, 10, 2, 1, 0, 311⟩,
       ⟨30, 9, 6, 54, 37, 24, 0, 2010⟩,
       ⟨0, 1, 0, 0, 7, 0, 0, 322⟩,
       ⟨10, 1, 1, 30, 6, 5, 0, 73⟩,
       ⟨12, 2, 1, 42, 14, 12, 0, 110⟩] rfl
  · exact IncidenceCut.upper (n := 87) (k := 9) (E := 57) (by decide) (by decide)
      [⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
       ⟨10, 0, 1, 30, 0, 0, 0, 0⟩,
       ⟨12, 0, 1, 42, 0, 0, 0, 0⟩,
       ⟨14, 0, 1, 56, 0, 0, 0, 0⟩,
       ⟨16, 0, 1, 72, 0, 0, 0, 0⟩,
       ⟨16, 2, 7, 18, 4, 4, 0, 828⟩,
       ⟨6, 2, 1, 12, 10, 6, 0, 684⟩,
       ⟨12, 1, 1, 42, 7, 6, 0, 93⟩,
       ⟨14, 2, 1, 56, 16, 14, 0, 142⟩] rfl
  · exact IncidenceCut.upper (n := 107) (k := 10) (E := 73) (by decide) (by decide)
      [⟨8, 0, 1, 20, 0, 0, 0, 0⟩,
       ⟨10, 0, 1, 30, 0, 0, 0, 0⟩,
       ⟨12, 0, 1, 42, 0, 0, 0, 0⟩,
       ⟨14, 0, 1, 56, 0, 0, 0, 0⟩,
       ⟨18, 0, 1, 90, 0, 0, 0, 0⟩,
       ⟨9, 1, 4, 10, 2, 2, 0, 512⟩,
       ⟨3, 3, 1, 4, 14, 4, 0, 1266⟩,
       ⟨14, 1, 1, 56, 8, 7, 0, 115⟩,
       ⟨16, 2, 1, 72, 18, 16, 0, 178⟩] rfl
  · exact IncidenceCut.upper (n := 129) (k := 11) (E := 91) (by decide) (by decide)
      [⟨2, 0, 1, 2, 0, 0, 0, 0⟩,
       ⟨6, 0, 1, 12, 0, 0, 0, 0⟩,
       ⟨10, 0, 1, 30, 0, 0, 0, 0⟩,
       ⟨12, 0, 1, 42, 0, 0, 0, 0⟩,
       ⟨14, 0, 1, 56, 0, 0, 0, 0⟩,
       ⟨16, 0, 1, 72, 0, 0, 0, 0⟩,
       ⟨20, 0, 1, 110, 0, 0, 0, 0⟩,
       ⟨60, 15, 10, 120, 78, 45, 0, 10095⟩,
       ⟨16, 1, 1, 72, 9, 8, 0, 139⟩,
       ⟨18, 2, 1, 90, 20, 18, 0, 218⟩] rfl

end TruthMines.Results.ZarankiewiczExtremalBounds
