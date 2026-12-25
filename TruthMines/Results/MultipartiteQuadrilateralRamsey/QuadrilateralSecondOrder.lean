module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import TruthMines.Results.MultipartiteQuadrilateralRamsey.HighDegreePaths

/-!
# A second-order upper bound for the quadrilateral Turán number

Take H to be the vertices of degree greater than q and put h = |H|.
For d the degree and x the number of neighbours in H, the two path counts bound
the sums of x(x-1) and x(d-1). We give a single quadratic inequality in these
local data that works uniformly as the order grows.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MultipartiteQuadrilateralRamsey

open Finset

namespace SecondOrder

/-- On low vertices complete the square at 4(qx-h) = 7q(q-d).
On high vertices the minimum occurs on the first possible degree row, d = q+1. -/
private theorem local_bound {q h d x K L B : ℝ} (hx : 0 ≤ x) (hxd : x ≤ d)
    (hd : d ≤ q ∨ q+1 ≤ d)
    (hK : K = 56*q*h + 49*q^3) (hL : L = (105*q-121)*q^2 + 32*q*h)
    (hB : B = 105*q*h - 11025/64*q^2 - K + L*(q+1)) (hKL : K ≤ L) :
    K*(d-q) + L*x + (if q < d then B else 0) ≤
      16*q^2*(x*(x-1)) + 105*q^2*(x*(d-1)) + 16*h^2 +
      (if q < d then L*d else 0) := by
  rcases hd with hd | hd
  · simp only [ite_eq_right (not_lt.mpr hd)]
    rw [hK, hL]
    linarith only [sq_nonneg (4*(q*x-h) - 7*q*(q-d)),
      mul_nonneg (sq_nonneg q) (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hxd))]
  · have hg := mul_nonneg (sub_nonneg.mpr hKL) (sub_nonneg.mpr hd)
    simp only [ite_eq_left (show q < d by linarith)]
    rw [hB, hL]
    rw [hL] at hg
    linarith only [hg, sq_nonneg (32*(q*x-h)+105*q),
      mul_nonneg (sq_nonneg q) (mul_nonneg hx (sub_nonneg.mpr hd))]

private theorem cast_path (x d : ℕ) (h : x ≤ d) :
    (↑(x * (d-1)) : ℝ) = (x : ℝ) * ((d : ℝ)-1) := by
  by_cases hd : d = 0
  · simp [hd, show x = 0 by omega]
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]

private theorem path_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ¬ HasQuadrilateral G)
    (H : Finset V) :
    (∑ v, (neighboursIn G H v : ℝ)*((neighboursIn G H v : ℝ)-1)) ≤
      (H.card : ℝ)*((H.card : ℝ)-1) ∧
    (∑ v, (neighboursIn G H v : ℝ)*((degreeOf G v : ℝ)-1)) ≤
      (H.card : ℝ)*((Fintype.card V : ℝ)-1) := by
  have ha := Nat.cast_le (α := ℝ) |>.mpr (sum_paths_subset G hG (Subset.refl H))
  have hb := Nat.cast_le (α := ℝ) |>.mpr (sum_paths_from G hG H)
  rw [Nat.cast_sum, cast_path _ _ (le_refl _)] at ha
  rw [Nat.cast_sum, cast_path _ _ (card_le_univ _)] at hb
  constructor
  · simpa only [cast_path _ _ (le_refl _)] using ha
  · simpa only [fun v => cast_path _ _ (neighboursIn_le G H v)] using hb

/-- The two path counts give a quadratic constraint on the number of high
vertices h and the excess S - qn of the degree sum. -/
theorem degree_constraint {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ¬ HasQuadrilateral G)
    {k : ℕ} {n q : ℝ} (hn : n = Fintype.card V) (hk : q = k)
    (hq : 4 ≤ q) (hnq : n ≤ q^2) :
    let h : ℝ := (univ.filter fun v => q < (degreeOf G v : ℝ)).card
    let S : ℝ := ∑ v, (degreeOf G v : ℝ)
    (56*q*h + 49*q^3)*(S-q*n) + (81*q + 16*(q^2-n))*h^2 ≤
      (65*q^3 - 105*q^2*(q^2-n) + 11025/64*q^2)*h := by
  let H := univ.filter fun v => q < (degreeOf G v : ℝ)
  let h : ℝ := H.card
  let K := 56*q*h + 49*q^3
  let L := (105*q-121)*q^2 + 32*q*h
  let B := 105*q*h - 11025/64*q^2 - K + L*(q+1)
  have hq' : 0 ≤ q := by linarith
  have hh : h ≤ n := by
    rw [hn]
    exact Nat.cast_le.mpr (card_le_univ H)
  have hKL : K ≤ L := by
    unfold K L
    linarith only [mul_le_mul_of_nonneg_left (hh.trans hnq) hq',
      mul_le_mul_of_nonneg_right hq (sq_nonneg q), sq_nonneg q]
  have hd (v : V) : (degreeOf G v : ℝ) ≤ q ∨ q+1 ≤ (degreeOf G v : ℝ) := by
    rw [hk]
    exact_mod_cast (show degreeOf G v ≤ k ∨ k+1 ≤ degreeOf G v by omega)
  have hs := sum_le_sum (s := univ) fun v _ =>
    local_bound (K := K) (L := L) (B := B) (h := h)
      (Nat.cast_nonneg (neighboursIn G H v)) (Nat.cast_le.mpr (neighboursIn_le G H v))
      (hd v) rfl rfl rfl hKL
  have he : ∑ v, (neighboursIn G H v : ℝ) = ∑ v ∈ H, (degreeOf G v : ℝ) := by
    exact_mod_cast sum_neighboursIn G H
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_filter, he, sum_const,
    nsmul_eq_mul, card_univ, ← hn] at hs
  obtain ⟨ha,hb⟩ := path_bound G hG H
  rw [← hn] at hb
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ 16*q^2 by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 105*q^2 by positivity)
  unfold B K L h H at hs
  unfold H at ha' hb'
  dsimp only
  linarith only [hs, ha', hb']

/-- Substitute n = q² - wq and test the putative excess (c - w/2)q².
The error 1/1000 absorbs the lower order term when q ≥ 200000. -/
private noncomputable def margin (c w q h : ℝ) : ℝ :=
  (56*h + 49*q^2)*((c-w/2)*q^2) + (81+16*w)*h^2 -
    (65-105*w+1/1000)*q^2*h

private theorem interpolate {a b c w q h : ℝ} (hab : a < b) (ha : a ≤ w) (hb : w ≤ b)
    (pa : 0 < margin c a q h) (pb : 0 < margin c b q h) :
    0 < margin c w q h := by
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr hab.le)
  rw [show (b-a)*margin c w q h =
    (b-w)*margin c a q h + (w-a)*margin c b q h by unfold margin; ring]
  rcases ha.eq_or_lt with he | he
  · rw [← he]
    simpa using mul_pos (sub_pos.mpr hab) pa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb) pa.le)
    (mul_pos (sub_pos.mpr he) pb)

private theorem excess_lt {n q h S c w : ℝ}
    (hq : 200000 ≤ q) (hh : 0 ≤ h) (hw : q^2-n = w*q)
    (hm : 0 < margin c w q h)
    (hs : (56*q*h + 49*q^3)*(S-q*n) + (81*q + 16*(q^2-n))*h^2 ≤
      (65*q^3 - 105*q^2*(q^2-n) + 11025/64*q^2)*h) :
    S-q*n < (c-w/2)*q^2 := by
  by_contra! hle
  have hp : 0 < q := by linarith
  have he := mul_le_mul_of_nonneg_left hle (show 0 ≤ 56*q*h + 49*q^3 by positivity)
  have he' := mul_le_mul_of_nonneg_right (show 11025/64 ≤ q/1000 by linarith)
    (show 0 ≤ q^2*h by positivity)
  rw [hw] at hs
  unfold margin at hm
  linarith only [hs, he, he', mul_pos hp hm]

private theorem sqrt_estimate {n q : ℝ} (hn : 0 ≤ n) (hq : 0 < q) (hnq : n ≤ q^2) :
    n*q - n*Real.sqrt n ≤ q*(q^2-n)/2 := by
  have hr := Real.sq_sqrt hn
  have ht := Real.sqrt_le_iff.mpr ⟨hq.le, hnq⟩
  have hb := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg n)
  have hd : 0 ≤ q^2+q*Real.sqrt n-2*n := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr ht) hd, congrArg (q * ·) hr]

private theorem window_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ¬ HasQuadrilateral G)
    {k : ℕ} {n q c a b : ℝ} (hn : n = Fintype.card V) (hk : q = k)
    (hq : 200000 ≤ q) (hc : c ≤ 1) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hl : a*q ≤ q^2-n) (hu : q^2-n ≤ b*q)
    (hm : ∀ w h : ℝ, a ≤ w → w ≤ b → 0 < margin c w q h) :
    (∑ v, (degreeOf G v : ℝ)) < n*Real.sqrt n + (c+1/10000)*n := by
  have hp : 0 < q := by linarith
  have hn' : 0 ≤ n := hn.symm ▸ Nat.cast_nonneg _
  have hnq : n ≤ q^2 := by linarith [mul_nonneg ha hp.le]
  have hs := degree_constraint G hG hn hk (by linarith) hnq
  let w := (q^2-n)/q
  have hw : q^2-n = w*q := (div_mul_cancel₀ _ hp.ne').symm
  have hw₁ : a ≤ w := (le_div_iff₀ hp).mpr hl
  have hw₂ : w ≤ b := (div_le_iff₀ hp).mpr hu
  have he := excess_lt hq (Nat.cast_nonneg _) hw (hm w _ hw₁ hw₂) hs
  have ht : q^2-n ≤ q := by linarith [mul_le_mul_of_nonneg_right hb hp.le]
  have hd : c*q^2 ≤ (c+1/10000)*n := by
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hnq), ht,
      mul_le_mul_of_nonneg_right hq hp.le, hp]
  linarith only [hd, he, sqrt_estimate hn' hp hnq, congrArg (q * ·) hw]

private theorem card_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) = (∑ v, (degreeOf G v : ℝ))/2 := by
  have he (v : V) : degreeOf G v = G.degree v := by
    have hn : neighborFinsetOf G v = G.neighborFinset v := by
      ext w
      simp [neighborFinsetOf]
    rw [degreeOf, hn, G.card_neighborFinset_eq_degree]
  simp only [he, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Every integer n between k² - k/8 and k² admits the linear term
3n/32 in the upper bound on the number of edges. -/
theorem near_square_aux {k n : ℕ} (hk : 200000 ≤ k) (hl : 8*k^2 ≤ 8*n+k) (hu : n ≤ k^2)
    {V : Type} [Fintype V] [DecidableEq V] (hn : Fintype.card V = n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ¬ HasQuadrilateral G) :
    (G.edgeFinset.card : ℝ) < (n : ℝ)*Real.sqrt n/2 + 3/32*n := by
  rw [card_edges]
  have hq : (200000 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have he : 8*(k : ℝ)^2 ≤ 8*n+k := by exact_mod_cast hl
  have ht : (n : ℝ) ≤ (k : ℝ)^2 := by exact_mod_cast hu
  suffices (∑ v, (degreeOf G v : ℝ)) <
      (n : ℝ)*Real.sqrt n + (1874/10000+1/10000)*n by linarith
  apply window_bound G hG (congrArg Nat.cast hn.symm) rfl hq (a := 0) (b := 1/8)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  intro w h ha hb
  apply interpolate (by norm_num) ha hb
  · unfold margin
    linarith only [sq_nonneg (162*h - 545066/10000*(k : ℝ)^2), pow_pos hp 4]
  · unfold margin
    linarith only [sq_nonneg (166*h - 448816/10000*(k : ℝ)^2), pow_pos hp 4]

/-- On the subinterval k² - k/10 ≤ n ≤ k² - k/20, the saving
relative to n^(3/2)/2 + n/4 is at least 157n/1000. -/
theorem below_square_aux {k n : ℕ} (hk : 200000 ≤ k) (hl : 10*k^2 ≤ 10*n+k)
    (hu : 20*n+k ≤ 20*k^2)
    {V : Type} [Fintype V] [DecidableEq V] (hn : Fintype.card V = n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ¬ HasQuadrilateral G) :
    (G.edgeFinset.card : ℝ) < (n : ℝ)*Real.sqrt n/2 + 93/1000*n := by
  rw [card_edges]
  have hq : (200000 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have he : 10*(k : ℝ)^2 ≤ 10*n+k := by exact_mod_cast hl
  have ht : 20*(n : ℝ)+k ≤ 20*(k : ℝ)^2 := by exact_mod_cast hu
  suffices (∑ v, (degreeOf G v : ℝ)) <
      (n : ℝ)*Real.sqrt n + (1859/10000+1/10000)*n by linarith
  apply window_bound G hG (congrArg Nat.cast hn.symm) rfl hq (a := 1/20) (b := 1/10)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  intro w h ha hb
  apply interpolate (by norm_num) ha hb
  · unfold margin
    linarith only [sq_nonneg (818/5*h - 507406/10000*(k : ℝ)^2), pow_pos hp 4]
  · unfold margin
    linarith only [sq_nonneg (826/5*h - 468906/10000*(k : ℝ)^2), pow_pos hp 4]

/-- Each pair (k,j) indexes an order in the narrower window. -/
private def orderAt (p : ℕ × ℕ) := p.1^2 - p.1/10 + p.2

private theorem orderAt_bounds {m : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ Ioc m (2*m) ×ˢ range (m/20)) :
    10*p.1^2 ≤ 10*orderAt p + p.1 ∧ 20*orderAt p + p.1 ≤ 20*p.1^2 ∧
    0 < orderAt p ∧ orderAt p ≤ (2*m)^2 := by
  obtain ⟨⟨hl,hu⟩,hj⟩ := show (m < p.1 ∧ p.1 ≤ 2*m) ∧ p.2 < m/20 by
    simpa using hp
  have he : p.1 ≤ p.1^2 := by nlinarith
  have ht := Nat.pow_le_pow_left hu 2
  unfold orderAt
  omega

private theorem orderAt_strict {m : ℕ} {p r : ℕ × ℕ}
    (hp : p ∈ Ioc m (2*m) ×ˢ range (m/20)) (hk : p.1 < r.1) :
    orderAt p < orderAt r := by
  have hu := (orderAt_bounds hp).2.1
  have hs : (p.1+1)*r.1 ≤ r.1^2 := by nlinarith
  have ht : p.1^2 ≤ p.1*r.1 := by nlinarith
  unfold orderAt at *
  nlinarith [show r.1^2 - r.1/10 + r.1/10 ≥ r.1^2 by omega,
    show 10*(r.1/10) ≤ r.1 by omega]

/-- At least one percent of orders up to every N ≥ 400000² satisfy the
improved bound with linear coefficient 0.093. -/
theorem positive_density_aux (N : ℕ) (hN : 400000^2 ≤ N) :
    ∃ T : Finset ℕ, T ⊆ Icc 1 N ∧ N ≤ 100*T.card ∧
      ∀ n ∈ T, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ¬ HasQuadrilateral G →
          (G.edgeFinset.card : ℝ) < (n : ℝ)*Real.sqrt n/2 + 93/1000*n := by
  let m := N.sqrt/2
  let P := Ioc m (2*m) ×ˢ range (m/20)
  have hm : 200000 ≤ m := by
    have := Nat.le_sqrt'.mpr hN
    unfold m
    omega
  have hl : (2*m)^2 ≤ N := (Nat.pow_le_pow_left (by unfold m; omega) 2).trans (Nat.sqrt_le' N)
  have hu : N < (2*m+2)^2 :=
    (Nat.lt_succ_sqrt' N).trans_le (Nat.pow_le_pow_left (by unfold m; omega) 2)
  refine ⟨P.image orderAt, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have ht := (orderAt_bounds hp).2.2
    exact mem_Icc.mpr ⟨ht.1,ht.2.trans hl⟩
  · have hinj : Set.InjOn orderAt P := by
      intro p hp r hr he
      rcases lt_trichotomy p.1 r.1 with h | h | h
      · exact ((orderAt_strict hp h).ne he).elim
      · unfold orderAt at he
        rw [h] at he
        exact Prod.ext h (by omega)
      · exact ((orderAt_strict hr h).ne he.symm).elim
    rw [card_image_of_injOn hinj]
    simp only [P, card_product, Nat.card_Ioc, card_range, show 2*m-m=m by omega]
    nlinarith [show m ≤ 20*(m/20)+19 by omega]
  · intro n hn V _ _ hv G _ hG
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hl',hu',_⟩ := orderAt_bounds hp
    have hk := (mem_Ioc.mp (mem_product.mp hp).1).1
    exact below_square_aux (hm.trans hk.le) hl' hu' hv G hG

end SecondOrder
end TruthMines.Results.MultipartiteQuadrilateralRamsey
