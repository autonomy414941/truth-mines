module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The angular bound in a normal cone of the even half-cube. -/

public section

namespace TruthMines.Results.BorsukEightDimensionalCover

open Finset
open scoped BigOperators

private abbrev V := Fin 7 → ℝ

private lemma linear_interval {l u x a b : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h₀ : 0 ≤ a + b*l) (h₁ : 0 ≤ a + b*u) : 0 ≤ a + b*x := by
  rcases le_total 0 b with h | h
  · nlinarith [mul_nonneg h (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hu)]

private lemma rectangle {l u m n x y a b c d : ℝ} (hx : l ≤ x) (hx' : x ≤ u)
    (hy : m ≤ y) (hy' : y ≤ n)
    (h₀₀ : 0 ≤ a + b*l + c*m + d*l*m)
    (h₀₁ : 0 ≤ a + b*l + c*n + d*l*n)
    (h₁₀ : 0 ≤ a + b*u + c*m + d*u*m)
    (h₁₁ : 0 ≤ a + b*u + c*n + d*u*n) :
    0 ≤ a + b*x + c*y + d*x*y := by
  have edge (z : ℝ) (h₀ : 0 ≤ a + b*z + c*m + d*z*m)
      (h₁ : 0 ≤ a + b*z + c*n + d*z*n) :
      0 ≤ a + b*z + c*y + d*z*y := by
    have := linear_interval (a := a+b*z) (b := c+d*z) hy hy' (by linarith) (by linarith)
    linarith
  have := linear_interval (a := a+c*y) (b := b+d*y) hx hx'
    (by linarith [edge l h₀₀ h₀₁]) (by linarith [edge u h₁₀ h₁₁])
  linarith

private lemma corner_bound {b c s t : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/5)
    (hc : 0 ≤ c) (hc' : c ≤ 1/5)
    (hs : s ≤ 25/59-b) (hs' : s ≤ 1-5*b)
    (ht : t ≤ 25/59-c) (ht' : t ≤ 1-5*c) :
    -(255/13924) ≤ b+c-7*b*c-2*b*t-2*c*s := by
  rcases le_total b (17/118) with hb₀ | hb₀ <;>
    rcases le_total c (17/118) with hc₀ | hc₀
  · have := rectangle (a := 255/13924) (b := 9/59) (c := 9/59) (d := -3)
      hb hb₀ hc hc₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [mul_nonneg hb (sub_nonneg.mpr ht), mul_nonneg hc (sub_nonneg.mpr hs)]
  · have := rectangle (a := 255/13924) (b := -1) (c := 9/59) (d := 5)
      hb hb₀ hc₀ hc' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [mul_nonneg hb (sub_nonneg.mpr ht'), mul_nonneg hc (sub_nonneg.mpr hs)]
  · have := rectangle (a := 255/13924) (b := 9/59) (c := -1) (d := 5)
      hb₀ hb' hc hc₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [mul_nonneg hb (sub_nonneg.mpr ht), mul_nonneg hc (sub_nonneg.mpr hs')]
  · have := rectangle (a := 255/13924) (b := -1) (c := -1) (d := 13)
      hb₀ hb' hc₀ hc' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [mul_nonneg hb (sub_nonneg.mpr ht'), mul_nonneg hc (sub_nonneg.mpr hs')]

/-- After the signs of a vertex have been removed, pairwise sums are nonnegative
and the sum of the coordinates dominates each weighted axis. -/
structure InSignCone (x : Fin 7 → ℝ) : Prop where
  pair : ∀ i j, i ≠ j → 0 ≤ x i + x j
  axis : ∀ i, 59 * x i ≤ 25 * ∑ j, x j

private lemma scaled_cone {x : V} (hx : InSignCone x) {r : ℝ} (hr : 0 ≤ r) :
    InSignCone (fun i => r * x i) := by
  constructor
  · intro i j hij
    nlinarith [mul_nonneg hr (hx.pair i j hij)]
  · intro i
    rw [← Finset.mul_sum]
    nlinarith [mul_nonneg hr (sub_nonneg.mpr (hx.axis i))]

private lemma neg_witness {x : V} (hx : InSignCone x) (h : ¬ ∀ i, 0 ≤ x i) :
    ∃ i, x i < 0 ∧ ∀ k, k ≠ i → -x i ≤ x k := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi, fun k hk => by linarith [hx.pair k i hk]⟩

private lemma sum_erase (x : V) (i : Fin 7) :
    ∑ k ∈ (univ.erase i), x k = (∑ k, x k) - x i := by
  linarith [Finset.sum_erase_add (univ : Finset (Fin 7)) x (mem_univ i)]

private lemma nonneg_against_cone {x y : V} (hx : InSignCone x) (hy : InSignCone y)
    (h : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) : 0 ≤ ∑ i, x i * y i := by
  by_cases h' : ∀ i, 0 ≤ y i
  · exact sum_nonneg (fun i _ => mul_nonneg (h i) (h' i))
  obtain ⟨j, hj, hrest⟩ := neg_witness hy h'
  have hu := hx.axis j
  rw [hs] at hu
  have hp : (∑ i ∈ univ.erase j, x i) * (-y j) ≤
      ∑ i ∈ univ.erase j, x i * y i := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrest i (mem_erase.mp hi).1) (h i)
  rw [sum_erase, hs, sum_erase] at hp
  nlinarith [mul_nonneg (show 0 ≤ 1-2*x j by linarith) (le_of_lt (neg_pos.mpr hj))]

private lemma off_sum (x : V) (i j : Fin 7) (hij : i ≠ j) :
    ∑ k ∈ (univ.erase i).erase j, x k = (∑ k, x k) - x i - x j := by
  have h := Finset.sum_erase_add (univ.erase i) x (show j ∈ univ.erase i by simp [(Ne.symm hij)])
  rw [sum_erase] at h
  linarith

private lemma min_bounds {x : V} {i j : Fin 7} (hij : i ≠ j) (hx : InSignCone x)
    (hs : ∑ i, x i = 1) (h : ∀ k, k ≠ i → -x i ≤ x k) :
    -x i ≤ 1/5 ∧ x j + x i ≤ 25/59 - (-x i) ∧ x j + x i ≤ 1-5*(-x i) := by
  have hh : (univ.erase i).card = 6 := by simp
  have h₂ : ((univ.erase i).erase j).card = 5 := by
    rw [Finset.card_erase_of_mem (show j ∈ univ.erase i by simp [(Ne.symm hij)]), hh]
  have hfirst := sum_le_sum (s := univ.erase i)
    (f := fun _ => -x i) (g := x) (fun k hk => h k (mem_erase.mp hk).1)
  have hsecond := sum_le_sum (s := (univ.erase i).erase j)
    (f := fun _ => -x i) (g := x) (fun k hk => h k (mem_erase.mp (mem_erase.mp hk).2).1)
  simp only [sum_const, hh, h₂, nsmul_eq_mul, Nat.cast_ofNat] at hfirst hsecond
  rw [sum_erase, hs] at hfirst
  rw [off_sum x i j hij, hs] at hsecond
  have ha := hx.axis j
  rw [hs] at ha
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma normalized_dot {x y : V} (hx : InSignCone x) (hy : InSignCone y)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) :
    -(255/13924 : ℝ) ≤ ∑ i, x i*y i := by
  by_cases nx : ∀ i, 0 ≤ x i
  · linarith [nonneg_against_cone hx hy nx sx]
  by_cases ny : ∀ i, 0 ≤ y i
  · have := nonneg_against_cone hy hx ny sy
    simpa only [mul_comm] using (show -(255/13924 : ℝ) ≤ ∑ i, y i*x i by linarith)
  obtain ⟨i, hi, hix⟩ := neg_witness hx nx
  obtain ⟨j, hj, hjy⟩ := neg_witness hy ny
  by_cases hij : i = j
  · subst j
    have hdot : 0 ≤ ∑ k, x k*y k := by
      apply sum_nonneg
      intro k _
      by_cases hk : k = i
      · subst k
        exact mul_nonneg_of_nonpos_of_nonpos hi.le hj.le
      · exact mul_nonneg (by linarith [hix k hk]) (by linarith [hjy k hk])
    linarith
  obtain ⟨hb, hs, hs'⟩ := min_bounds hij hx sx hix
  obtain ⟨hc, ht, ht'⟩ := min_bounds (Ne.symm hij) hy sy hjy
  have hbnd := corner_bound (by linarith : 0 ≤ -x i) hb (by linarith : 0 ≤ -y j) hc hs hs' ht ht'
  let K := (univ.erase i).erase j
  have hcard : K.card = 5 := by
    change ((univ.erase i).erase j).card = 5
    rw [Finset.card_erase_of_mem (show j ∈ univ.erase i by simp [(Ne.symm hij)])]
    simp
  have hprod : 0 ≤ ∑ k ∈ K, (x k + x i)*(y k + y j) := by
    apply sum_nonneg
    intro k hk
    obtain ⟨hk', hk''⟩ := mem_erase.mp (show k ∈ (univ.erase i).erase j from hk)
    exact mul_nonneg (by linarith [hix k (mem_erase.mp hk'').1]) (by linarith [hjy k hk'])
  simp only [add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, hcard,
    nsmul_eq_mul, Nat.cast_ofNat] at hprod
  dsimp only [K] at hprod
  rw [off_sum (fun k => x k*y k) i j hij, off_sum x i j hij, off_sum y i j hij, sx, sy] at hprod
  nlinarith

private lemma modified_dot {x y : V} (hx : InSignCone x) (hy : InSignCone y)
    (sx : 0 < ∑ i, x i) (sy : 0 < ∑ i, y i) :
    0 ≤ (1-61/1000) * (∑ i, x i*y i) + (2*(61/1000)/7) * (∑ i, x i) * ∑ i, y i := by
  let X := ∑ i, x i
  let Y := ∑ i, y i
  have hX : 0 < X := sx
  have hY : 0 < Y := sy
  have hsx : ∑ i, X⁻¹*x i = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hX.ne'
  have hsy : ∑ i, Y⁻¹*y i = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hY.ne'
  have h := normalized_dot (scaled_cone hx (inv_nonneg.mpr hX.le))
    (scaled_cone hy (inv_nonneg.mpr hY.le)) hsx hsy
  have eq : (∑ i, (X⁻¹*x i)*(Y⁻¹*y i)) = (∑ i, x i*y i)/(X*Y) := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq, le_div_iff₀ (mul_pos hX hY)] at h
  change 0 ≤ (1-61/1000) * (∑ i, x i*y i) + (2*(61/1000)/7)*X*Y
  nlinarith only [h, mul_pos hX hY]

/-- In the even half-cube cone, the coordinate inner product is at least
minus 61/1000 times the product of the Euclidean lengths. -/
theorem sign_angle (x y : EuclideanSpace ℝ (Fin 7))
    (hx : InSignCone (fun i => x i)) (hy : InSignCone (fun i => y i))
    (sx : 0 < ∑ i, x i) (sy : 0 < ∑ i, y i) :
    -(61/1000 : ℝ)*‖x‖*‖y‖ ≤ inner ℝ x y := by
  have h := modified_dot hx hy sx sy
  let z : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 fun i => (2/7 : ℝ)*(∑ k, y k)-y i
  have hnorm : ‖z‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change (∑ i, ((2/7 : ℝ)*(∑ k, y k)-y i)^2) = _
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum,
      nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hcs := real_inner_le_norm x z
  rw [hnorm] at hcs
  have hinner : inner ℝ x z =
      (2/7 : ℝ) * (∑ i, x i) * (∑ i, y i) - ∑ i, x i*y i := by
    simp [PiLp.inner_apply, z, sub_mul, sum_sub_distrib, ← mul_sum]
    rw [show (∑ i, y i*x i) = ∑ i, x i*y i from sum_congr rfl fun _ _ => mul_comm _ _]
    ring
  rw [hinner] at hcs
  have hxy : inner ℝ x y = ∑ i, x i*y i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hxy]
  linarith only [h, hcs]

end TruthMines.Results.BorsukEightDimensionalCover
