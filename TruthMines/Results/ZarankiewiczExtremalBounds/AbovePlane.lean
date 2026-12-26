module

public import TruthMines.Results.ZarankiewiczExtremalBounds.HighRows

/-!
# A regularity window above the projective-plane order

For `q ≥ 4` and `n = q² + q + 1 + s` with `144s + 153 ≤ 55q`, every rectangle-free
square matrix with at least `(q+1)n` ones has constant row and column degree
`q+1`. There is no prime-power assumption. For the larger range `s < q`,
we also bound the possible positive gain over this regular weight.

Take `k = q+1`. For a column of degree `d` meeting `x` of the `h` high rows,
set `δ = (k-d)₊` and `η = 1[d>k]`. The key square is

    (5(kx-h) - 8k(δ-η))².

After summation the mixed term is controlled by the neighbourhood load.
The residual involving the opposite high count is absorbed by the same
estimate on the transpose.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset

private theorem centered (k h x : ℕ) :
    2 * k * h * x ≤ k^2 * x^2 + h^2 := by
  zify
  linarith only [sq_nonneg ((k : ℤ) * x - h)]

private theorem local_square (k h d x : ℕ) (hxd : x ≤ d) :
    144 * k^3 * x + 50 * k * h * x + 80 * k * h * (if k < d then 1 else 0) ≤
      25 * k^2 * x^2 + 64 * k^3 * (k - d) + 64 * k^2 * (if k < d then 1 else 0) +
      144 * k^2 * (x * d) + 80 * k * h * (k - d) + 25 * h^2 := by
  split
  next hd =>
    rw [Nat.sub_eq_zero_of_le hd.le]
    have hm := Nat.mul_le_mul_left (k^2 * x) hd
    zify at hm ⊢
    linarith only [sq_nonneg (5 * ((k : ℤ) * x - h) + 8 * k), hm,
      show 0 ≤ (k : ℤ)^2 * x by positivity]
  next hd =>
    have hd' : d ≤ k := by omega
    have hm := Nat.mul_le_mul_left (k^2 * (k - d)) hxd
    zify [hd'] at hm ⊢
    linarith only [sq_nonneg (5 * ((k : ℤ) * x - h) - 8 * k * (k - d)), hm]

variable {n k : ℕ} {M : BinaryMatrix n}

/-- The sum of `(kx-h)²` and the pair bound give `2h ≤ k²` when `n < k²`. -/
private theorem highCount_half (hM : RectangleFree M) (hn : n < k^2) :
    2 * highCount M k ≤ k^2 := by
  let h := highCount M k
  let P := excess M k
  have he : h ≤ P := highCount_le_excess M k
  have ht := sum_le_sum (s := univ) (fun c _ => centered k h (highInc M k c))
  rw [← mul_sum, sum_highInc, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin] at ht
  simp at ht
  change 2 * k * h * (k * h + P) ≤ k^2 * _ + n * h^2 at ht
  have hs : k^2 * (∑ c, highInc M k c ^ 2) ≤ k^2 * (h^2 + (k-1)*h + P) :=
    Nat.mul_le_mul_left _ (highInc_squares k hM)
  by_contra! hgt
  change k^2 < 2 * h at hgt
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
  have hp : 0 < P := by omega
  have hb : (k-1)*h + P ≤ k*P := by
    have := Nat.mul_le_mul_left (k-1) he
    linarith only [this, congrArg (· * P) (Nat.sub_add_cancel hk)]
  have hg := Nat.mul_lt_mul_of_pos_right hgt (show 0 < k * P by positivity)
  linarith only [ht, hs, Nat.mul_le_mul_left (k^2) hb, hg, Nat.mul_le_mul_right (h^2) hn.le]

private theorem sum_square (M : BinaryMatrix n) (k : ℕ) :
    let h := highCount M k
    let j := highCount (transposeMatrix M) k
    let D := deficit (transposeMatrix M) k
    let t := k*h + excess M k
    144*k^3*t + 50*k*h*t + 80*k*h*j ≤
      25*k^2*(∑ c, highInc M k c ^ 2) + 64*k^3*D + 64*k^2*j +
      144*k^2*(∑ c, highInc M k c * colDeg M c) + 80*k*h*D + 25*(n*h^2) := by
  have ht := sum_le_sum (s := univ) (fun c _ =>
    local_square k (highCount M k) (colDeg M c) _ (highInc_le M k c))
  simp only [sum_add_distrib, ← mul_sum, sum_highInc, sum_const, card_univ,
    Fintype.card_fin, sum_high_columns] at ht
  simpa [deficit, rowDeg_transposeMatrix] using ht

/-- Use the load and pair capacities for `Y = ∑ xd` and `X = ∑ x²`.
The column deficit `D` is at most `Q-E`, where `E` is a lower bound
on the gain over `kn`. The bound on `2h` absorbs the term in `h(Q-j)`. -/
private theorem scale_bound {s h j P Q D X Y E : ℕ}
    (hk : 1 ≤ k) (hn : n < k^2) (hn' : n - 1 + k = k^2 + s)
    (hh : 2*h ≤ k^2) (hp : 0 < h) (hj : j ≤ Q) (hd : D + E ≤ Q)
    (hx : X ≤ h^2 + (k-1)*h + P)
    (hy : Y ≤ (n-1)*h + (k*h+P))
    (ht : 144*k^3*(k*h+P) + 50*k*h*(k*h+P) + 80*k*h*j ≤
      25*k^2*X + 64*k^3*D + 64*k^2*j + 144*k^2*Y + 80*k*h*D + 25*(n*h^2)) :
    k*(144*(k-1)*P + 40*k*j) + 50*h*P + 64*k^2*E + 80*h*E <
      k*(25*((k-1)*h + P) + 104*k*Q + 64*j + 144*s*h) := by
  have he : Y ≤ (k^2+s)*h + P := by rw [← hn']; linarith
  have hcross : 80*k*h*(D + E) + 40*k^3*j ≤ 80*k*h*j + 40*k^3*Q := by
    have hu := Nat.mul_le_mul_right (Q-j) hh
    have hv := Nat.mul_le_mul_left (40*k) hu
    have hw := Nat.mul_le_mul_left (80*k*h) hd
    zify [hj] at hv hw ⊢
    linarith only [hv, hw]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
  have h₁ := Nat.mul_le_mul_left (25*k^2) hx
  have h₂ := Nat.mul_le_mul_left (144*k^2) he
  have h₃ := Nat.mul_le_mul_left (64*k^3) hd
  have h₄ := Nat.mul_lt_mul_of_pos_right hn (show 0 < 25*h^2 by positivity)
  zify [hk] at h₁ h₂ h₃ h₄ ht hcross ⊢
  linarith only [h₁, h₂, h₃, h₄, ht, hcross]

private theorem high_side {s E : ℕ} (hM : RectangleFree M)
    (hk : 1 ≤ k) (hn : n < k^2) (hn' : n - 1 + k = k^2 + s)
    (hw : k*n + E ≤ totalOnes M) :
    let h := highCount M k
    let j := highCount (transposeMatrix M) k
    let P := excess M k
    let Q := excess (transposeMatrix M) k
    k*(144*(k-1)*P + 40*k*j) + 50*h*P + 64*k^2*E + 80*h*E + (if 0 < P then 1 else 0) ≤
      k*(25*((k-1)*h + P) + 104*k*Q + 64*j + 144*s*h) := by
  dsimp only
  have hj := highCount_le_excess (transposeMatrix M) k
  split
  next hp =>
    have hd := excess_balance (transposeMatrix M) k
    rw [totalOnes_transposeMatrix] at hd
    exact scale_bound (E := E) hk hn hn' (highCount_half hM hn) (highCount_pos_of_excess_pos M k hp)
      hj (by omega) (highInc_squares k hM) (highInc_load k hM) (sum_square M k)
  next hp =>
    have hm := highCount_le_excess M k
    have he := excess_balance M k
    rw [show highCount M k = 0 by omega, show excess M k = 0 by omega, show E = 0 by omega]
    linarith only [Nat.mul_le_mul_left (k^2) hj,
      Nat.zero_le (k^2 * excess (transposeMatrix M) k), Nat.zero_le (k * highCount (transposeMatrix M) k)]

/-- The two estimates together retain a quadratic penalty in the total
number of high vertices, and a mixed term with the weight above the baseline. -/
private theorem combined_bound {s E : ℕ} (hM : RectangleFree M)
    (hk : 5 ≤ k) (hn : n < k^2) (hn' : n - 1 + k = k^2 + s)
    (hw : k*n + E ≤ totalOnes M) (hp : 0 < excess M k) :
    let H := highCount M k + highCount (transposeMatrix M) k
    128*k^2*E + 25*H^2 + 80*H*E + k*(55*k)*H < k*(144*s + 208)*H := by
  have hr := high_side hM (by omega) hn hn' hw
  have hc := high_side (E := E) (transposeMatrix_rectangleFree hM) (by omega) hn hn'
    (by rwa [totalOnes_transposeMatrix])
  have ht : transposeMatrix (transposeMatrix M) = M := rfl
  dsimp only at hr hc ⊢
  rw [ht] at hc
  have ha : 25 + 104*k ≤ 144*(k-1) := by omega
  let H := highCount M k + highCount (transposeMatrix M) k
  let T := excess M k + excess (transposeMatrix M) k
  have hle : H ≤ T := Nat.add_le_add (highCount_le_excess M k)
    (highCount_le_excess (transposeMatrix M) k)
  have he := Nat.mul_le_mul_left k (Nat.mul_le_mul_right (T-H) ha)
  have hf := Nat.mul_le_mul_left (highCount M k) (highCount_le_excess M k)
  have hg := Nat.mul_le_mul_left (highCount (transposeMatrix M) k)
    (highCount_le_excess (transposeMatrix M) k)
  rw [ite_eq_left hp] at hr
  have hz := Nat.zero_le (if 0 < excess (transposeMatrix M) k then 1 else 0)
  have hk' : 1 ≤ k := by omega
  zify [hle, hk'] at he hf hg hr hc hz ⊢
  dsimp only [T, H] at he
  push_cast at he
  linarith only [he, hf, hg, hr, hc, hz,
    sq_nonneg ((highCount M k : ℤ) - highCount (transposeMatrix M) k)]

private theorem no_excess {s : ℕ} (hM : RectangleFree M)
    (hk : 5 ≤ k) (hn : n < k^2) (hn' : n - 1 + k = k^2 + s)
    (hw : k*n ≤ totalOnes M) (hs : 144*s + 208 ≤ 55*k) : excess M k = 0 := by
  by_contra! hpos
  have hb := combined_bound (E := 0) hM hk hn hn' hw (Nat.pos_of_ne_zero hpos)
  let H := highCount M k + highCount (transposeMatrix M) k
  dsimp only at hb
  exact (not_lt_of_ge ((Nat.mul_le_mul_right H (Nat.mul_le_mul_left k hs)).trans
    (Nat.le_add_left _ _))) hb

theorem rows_constant_of_no_excess (hw : k*n ≤ totalOnes M)
    (hp : excess M k = 0) : ∀ r, rowDeg M r = k := by
  have he := excess_balance M k
  have hz : deficit M k = 0 := by omega
  intro r
  have h₁ : rowDeg M r - k ≤ excess M k :=
    single_le_sum (f := fun i => rowDeg M i - k) (fun _ _ => Nat.zero_le _) (mem_univ r)
  have h₂ : k - rowDeg M r ≤ deficit M k :=
    single_le_sum (f := fun i => k - rowDeg M i) (fun _ _ => Nat.zero_le _) (mem_univ r)
  omega

/-- Above the projective-plane order, reaching the regular weight forces
regularity on both sides throughout a window of width linear in `q`. -/
theorem regular_above_plane {q s : ℕ} (hq : 4 ≤ q) (hs : 144*s + 153 ≤ 55*q)
    (hn : n = q^2 + q + 1 + s) (hM : RectangleFree M)
    (hw : (q+1)*n ≤ totalOnes M) :
    (∀ r, rowDeg M r = q+1) ∧ (∀ c, colDeg M c = q+1) := by
  have hlt : n < (q+1)^2 := by nlinarith
  have he : n - 1 + (q+1) = (q+1)^2 + s := by
    have := Nat.sub_add_cancel (show 1 ≤ n by omega)
    nlinarith
  have hw' : (q+1)*n ≤ totalOnes (transposeMatrix M) := by rwa [totalOnes_transposeMatrix]
  exact ⟨rows_constant_of_no_excess hw (no_excess hM (by omega) hlt he hw (by omega)),
    rows_constant_of_no_excess hw'
      (no_excess (transposeMatrix_rectangleFree hM) (by omega) hlt he hw' (by omega))⟩

/-- `z(q²+q+1+s; 2) ≤ (q+1)(q²+q+1+s)`, independently of plane existence. -/
theorem zarankiewicz_above_plane {q s : ℕ} (hq : 4 ≤ q) (hs : 144*s + 153 ≤ 55*q)
    (hn : n = q^2 + q + 1 + s) : ZarankiewiczRectangleFreeUpper n ((q+1)*n) := by
  intro M hM
  by_contra! h
  have hr := (regular_above_plane hq hs hn hM h.le).1
  rw [← sum_rowDeg_eq_totalOnes] at h
  simp [hr, mul_comm] at h

/-- A quadratic constraint on any positive gain over the regular weight.
Here and below the subtraction in the definition of the gap is truncated at zero. -/
theorem above_plane_gain {q s E : ℕ} (hq : 4 ≤ q) (hs : s < q)
    (hn : n = q^2 + q + 1 + s) (hM : RectangleFree M)
    (he : 0 < E) (hw : (q+1)*n + E ≤ totalOnes M) :
    let k := q+1
    let g := 144*s + 153 - 55*q
    80*E < k*g ∧ 12800*k^2*E < (k*g - 80*E)^2 := by
  let k := q+1
  let g := 144*s + 153 - 55*q
  let H := highCount M k + highCount (transposeMatrix M) k
  have hlt : n < k^2 := by unfold k; nlinarith
  have hn' : n - 1 + k = k^2 + s := by
    have := Nat.sub_add_cancel (show 1 ≤ n by omega)
    unfold k
    nlinarith
  have hp : 0 < excess M k := by
    have := excess_balance M k
    change k*n + E ≤ totalOnes M at hw
    omega
  have hb := combined_bound hM (by unfold k; omega) hlt hn' hw hp
  have hg : 144*s + 208 ≤ 55*k + g := by unfold k g; omega
  have ht : 128*k^2*E + 25*H^2 + 80*H*E < k*g*H := by
    have hu := Nat.mul_le_mul_right H (Nat.mul_le_mul_left k hg)
    change 128*k^2*E + 25*H^2 + 80*H*E + k*(55*k)*H < k*(144*s + 208)*H at hb
    linarith only [hu, hb]
  have hx : 80*E < k*g := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le H)
    rw [mul_right_comm 80]
    exact lt_of_le_of_lt (Nat.le_add_left _ _) ht
  refine ⟨hx, ?_⟩
  change 12800*k^2*E < (k*g - 80*E)^2
  zify [hx.le] at ht ⊢
  linarith only [ht, sq_nonneg (50*(H : ℤ) - (k*g - 80*E))]

/-- An explicit bound throughout the interval from the plane order up to
but excluding the next square. For positive gain the division is strict. -/
theorem zarankiewicz_above_plane_quadratic {q s : ℕ} (hq : 4 ≤ q) (hs : s < q)
    (hn : n = q^2 + q + 1 + s) :
    let k := q+1
    let g := 144*s + 153 - 55*q
    ZarankiewiczRectangleFreeUpper n (k*n + (k*g^2 - 1) / (12800*k + 80*g)) := by
  intro k g M hM
  by_cases hw : totalOnes M ≤ k*n
  · exact hw.trans (Nat.le_add_right _ _)
  let E := totalOnes M - k*n
  have he : 0 < E := Nat.sub_pos_of_lt (lt_of_not_ge hw)
  have he' : k*n + E ≤ totalOnes M := le_of_eq (Nat.add_sub_of_le (le_of_not_ge hw))
  obtain ⟨hx, ht⟩ := above_plane_gain hq hs hn hM he he'
  change 80*E < k*g at hx
  change 12800*k^2*E < (k*g - 80*E)^2 at ht
  have hu := Nat.mul_le_mul_left (k*g - 80*E) (Nat.sub_le (k*g) (80*E))
  have hv : E * (12800*k + 80*g) < k*g^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    zify [hx.le] at ht hu ⊢
    linarith only [ht, hu]
  have hd : E ≤ (k*g^2 - 1) / (12800*k + 80*g) :=
    (Nat.le_div_iff_mul_le (by unfold k; positivity)).mpr (by omega)
  exact (Nat.sub_le_iff_le_add'.mp hd)

end TruthMines.Results.ZarankiewiczExtremalBounds
