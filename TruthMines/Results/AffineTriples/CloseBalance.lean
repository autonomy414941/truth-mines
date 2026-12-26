module

public import TruthMines.Results.AffineTriples.UniformPrice
public import TruthMines.Results.AffineTriples.Allowance

/-! # Nearly balanced trits and the smaller parity class -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

private theorem coord_sq (u : Tri) (i : Fin 3) :
    (tot u - 3*u i)^2 ≤ 2*(3*pair u u - tot u ^ 2) := by
  unfold tot pair
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith only [sq_nonneg (u 0-u 1),sq_nonneg (u 1-u 2),sq_nonneg (u 2-u 0)]

theorem trit_large {X : ISet} {s : ℤ} (hs : Turn s)
    (hw : (10:ℝ)^22 ≤ wt X) (hm : missing X ≤ 1000000*wt X) (hD : GoodD X)
    (i : Fin 3) : 332*wt X ≤ 1000*bins X s i := by
  have hp := coord_sq (bins X s) i
  rw [bins_tot X hs] at hp
  have h := hD.linear
  rw [defect] at h
  rw [missing_eq X hs] at hm
  by_contra! hh
  have hsq := pow_le_pow_left₀ (show 0 ≤ wt X/250 by linarith only [hw])
    (show wt X/250 ≤ wt X - 3*bins X s i by linarith only [hh]) 2
  linarith only [hp,h,hm,hw,hsq,mul_le_mul_of_nonneg_left hw (wt_nonneg X)]

/-- A scarce parity would force a surplus in the unshifted deficit.
The covariance estimate uses the upper bound on each trit of a+b. -/
theorem costly_minority {a b : Tri} {x y W : ℝ} (ha : 0 ≤ a)
    (hax : tot a = x) (hb : tot b = y) (hw : x+y = W)
    (hh : 100*x ≤ 36*W) (hu : ∀ i, 332*W ≤ 1000*(a+b) i) :
    x*W/25 ≤ gap a b x y := by
  have h₀ : 0 ≤ x := hax ▸ add_nonneg (add_nonneg (ha 0) (ha 1)) (ha 2)
  have hc : pair a a + pair a b ≤ x*(336*W/1000) := by
    have H (i : Fin 3) : a i+b i ≤ 336*W/1000 := by
      have g₀ := hu 0
      have g₁ := hu 1
      have g₂ := hu 2
      simp only [tot,Pi.add_apply] at hax hb g₀ g₁ g₂
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith only [g₀,g₁,g₂,hax,hb,hw]
    rw [← hax]
    unfold pair tot
    linarith only [mul_le_mul_of_nonneg_left (H 0) (ha 0),
      mul_le_mul_of_nonneg_left (H 1) (ha 1),mul_le_mul_of_nonneg_left (H 2) (ha 2)]
  have he := trit_sq a
  rw [hax] at he
  unfold gap
  rw [← hw] at hc hh ⊢
  linarith only [hc,he,mul_le_mul_of_nonneg_left hh h₀,sq_nonneg x]

theorem deficit_cap (X : ISet) : defect X ≤ 3*missing X := by
  have h := trit_sq (bins X 1)
  rw [bins_tot X (Or.inl rfl)] at h
  unfold defect missing
  linarith only [h]

theorem minority_size (X : ISet) {s p q : ℤ} (hs : Turn s) (hop : Opp p q)
    (hw : (10:ℝ)^22 ≤ wt X) (hm : missing X ≤ 1000000*wt X)
    (hu : ∀ i, 332*wt X ≤ 1000*bins X s i)
    (hh : 100*wt (slice X 2 p) ≤ 36*wt X)
    (ha : GoodD (slice X 2 p)) (hb : GoodD (slice X 2 q)) :
    wt (slice X 2 p) ≤ 40000000 := by
  have P := parities X hop
  have hc := costly_minority (bins_nn _ s) (bins_tot _ hs) (bins_tot _ hs)
    P.weight.symm hh (by rw [← P.bins_add s]; exact hu)
  refine le_of_mul_le_mul_right ?_ (show 0 < wt X by linarith only [hw])
  linarith only [hc,parity_gap X hop hs,ha.linear,hb.linear,P.weight,
    hm,deficit_cap X,wt_nonneg X]

end TruthMines.Results.AffineTriples
