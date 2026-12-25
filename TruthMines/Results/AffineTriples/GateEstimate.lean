/-
Adapted from Green24/SharpGateEstimate.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.GateDefs

/-!
# One clipping correction

Write `q` for the center and `k` for the peak. On either clipped side,
completing the square in `z` bounds the gain by `15*(t-q)^2/8`, where
`t` is the clipping endpoint. For the lower endpoint `l`, the completed
square is centered at `d/2` with `d = 5*q - 3*l`. When `d ≤ 0` we use
the value at zero instead. These bounds do not require a maximizer.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples.GateClip

/-- At the spread threshold `16*l = 17*q`, we have `17*d = 29*l`. -/
private lemma square_of_ratio {d a : ℝ} (hd : 0 ≤ d) (h : 17*d ≤ 29*a) :
    d^2 ≤ 3*a^2 := by
  have hs : 0 ≤ 29*a + 17*d := by linarith only [hd, h]
  linarith only [mul_nonneg (sub_nonneg.mpr h) hs, sq_nonneg a]

set_option maxHeartbeats 600000 in
/-- Both regimes control the uncut peak and the gain at a lower endpoint
between `q` and `5*q/3`. In this range the lower constraint alone gives
`8*(k + 15*(l-q)^2/8) ≤ (5*q-3*l)^2 - 3*(l-x)^2`. -/
private lemma peak_and_lower {W x T C q k l : ℝ}
    (hq : 0 ≤ q) (heq : q = center W x) (hk : 4*k = 5*q^2 - x^2 - 3*T)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hr : Regime W x T C)
    (hl : 3*(l-x/3)^2 ≤ 2*T) :
    k ≤ C ∧ (q ≤ l → 3*l ≤ 5*q → k + 15*(l-q)^2/8 ≤ C) := by
  rcases hr with ⟨hbig, hcost⟩ | ⟨rfl, hspread⟩
  · have hx : 100*q ≤ 69*x := by
      rw [heq]
      unfold center
      unfold center at heq
      linarith only [hbig, heq, hq]
    have hpay : 5*q*x - 20001*x^2/10000 - 4*C ≤ T := by
      rw [heq]
      unfold center
      have hx0 : 0 ≤ x := by linarith only [hx, hq]
      nlinarith only [hcost, mul_nonneg hx0 (sub_nonneg.mpr hbig), sq_nonneg x]
    rcases le_total (21*x/10) (5*q) with hm | hm
    · constructor
      · have ha : 0 ≤ 69*x - 100*q := by linarith only [hq, hx]
        have hb : 0 ≤ 100*q - 42*x := by linarith only [hq, hm]
        linarith only [hk, hpay, hT, mul_nonneg ha hb, sq_nonneg x,
          mul_nonneg (by linarith only [hx] : 0 ≤ 69*x - 100*q) (by linarith only [hx,hq] : 0 ≤ x)]
      · intro hql hlq
        -- The gap times 24 dominates d*(5*q+2*x-3*d) + (5*q-2*x)*(2*x-d).
        have ha : 0 ≤ 5*q + 2*x - 3*(5*q-3*l) := by linarith only [hq, hx, hql]
        have hb : 0 ≤ 3*x/2 - (5*q-3*l) := by linarith only [hq, hx, hql]
        have hx0 : 0 ≤ x := by linarith only [hx,hq]
        have hprod := mul_le_mul
          (show x/10 ≤ 5*q-2*x by linarith only [hm])
          (show x/2 ≤ 2*x-(5*q-3*l) by linarith only [hb]) (by positivity)
          (by linarith only [hm,hx0])
        linarith only [hk, hpay, hl, mul_nonneg (sub_nonneg.mpr hlq) ha, hprod, sq_nonneg x]
    · constructor
      · have hs : 0 ≤ 21*x/10 + 5*q := by linarith only [hq, hm]
        linarith only [hk, hT, hC, mul_nonneg (sub_nonneg.mpr hm) hs, sq_nonneg x]
      · intro hql hlq
        have hs := square_of_ratio (a := x-l) (sub_nonneg.mpr hlq)
          (by linarith only [hq, hm, hql])
        linarith only [hk, hl, hs, hC]
  · have hs : 27*q^2 ≤ 16*T := by
      rw [heq]
      unfold center
      linarith only [hspread, sq_nonneg W]
    constructor
    · linarith only [hk, hs, hC, sq_nonneg q]
    · intro hql hlq
      rcases le_total (16*l) (17*q) with ht | ht
      · have ha : 0 ≤ q - 16*(l-q) := by linarith only [ht]
        have hb : 0 ≤ q + 16*(l-q) := by linarith only [hq, hql]
        linarith only [hk, hs, hC, mul_nonneg ha hb, sq_nonneg q]
      · have hd := square_of_ratio (a := l) (sub_nonneg.mpr hlq)
          (by linarith only [ht])
        linarith only [hk, hl, hd, hC]

/-- Completing the square for a single active correction at `t`. -/
private lemma gain (k q z t : ℝ) :
    base k q z + 3*(z-t)^2/4 ≤ k + 15*(t-q)^2/8 := by
  unfold base
  linarith only [sq_nonneg (2*z + 3*t - 5*q)]

set_option maxHeartbeats 600000 in
/-- A cut on the same side of `q` as `z` is absorbed if its endpoint is
between them. Otherwise use the completed square or the value at zero. -/
private lemma one_cut {k q W x T C l u : ℝ}
    (hq : 0 ≤ q) (hk : 4*k = 5*q^2 - x^2 - 3*T) (hC : 0 ≤ C)
    (hlu : l ≤ u) (hl : 3*(l-x/3)^2 ≤ 2*T) (hu : u ≤ q → (499/100*q-3*u)^2 ≤ 2*T)
    (hp : k ≤ C) (hc : q ≤ l → 3*l ≤ 5*q → k + 15*(l-q)^2/8 ≤ C) :
    Single k q l u W C := by
  intro z hz _
  rcases le_total z l with hzl | hlz
  · rw [cut, max_eq_left (sub_nonneg.mpr hzl), max_eq_right (sub_nonpos.mpr (hzl.trans hlu))]
    rcases le_total l q with hlq | hql
    · unfold base
      linarith only [hp, sq_nonneg (q-l), sq_nonneg (l-z),
        mul_nonneg (sub_nonneg.mpr hlq) (sub_nonneg.mpr hzl)]
    · rcases le_total (3*l) (5*q) with hd | hd
      · linarith only [gain k q z l, hc hql hd]
      · -- The value at zero is nonpositive since `3*l^2 ≤ 3*T + x^2`.
        unfold base
        linarith only [hk, hl, hC, sq_nonneg (l-x), sq_nonneg z,
          mul_nonneg (sub_nonneg.mpr hd) hz]
  · rw [cut, max_eq_right (sub_nonpos.mpr hlz)]
    rcases le_total z u with hzu | huz
    · rw [max_eq_right (sub_nonpos.mpr hzu)]
      unfold base
      linarith only [hp, sq_nonneg (z-q)]
    · rw [max_eq_left (sub_nonneg.mpr huz)]
      rcases le_total q u with hqu | huq
      · unfold base
        linarith only [hp, sq_nonneg (u-q), sq_nonneg (z-u),
          mul_nonneg (sub_nonneg.mpr hqu) (sub_nonneg.mpr huz)]
      · -- Here `5*q - 3*u = 2*q + 3*(q-u)` pays for the whole peak and gain.
        linarith only [gain k q z u, hk, hu huq, hC, sq_nonneg q, sq_nonneg x,
          sq_nonneg (q-u), mul_nonneg hq (sub_nonneg.mpr huq)]

/-- One clipping correction obeys the required bound in either regime. -/
theorem estimate : Estimate := by
  intro W x T C l u hx hW hT hC hr _ hlu hl hu
  have hq : 0 ≤ center W x := by
    unfold center
    linarith only [hx, hW]
  have hk : 4*peak W x T = 5*(center W x)^2 - x^2 - 3*T := by
    unfold peak
    ring
  obtain ⟨hp, hc⟩ := peak_and_lower hq rfl hk hT hC hr hl
  exact one_cut hq hk hC hlu hl hu hp hc

end TruthMines.Results.AffineTriples.GateClip
