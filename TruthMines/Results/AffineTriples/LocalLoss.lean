module

public import TruthMines.Results.AffineTriples.ParityGap

/-! # Unshifted losses force all six endpoint classes to be occupied -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

noncomputable section

def loss (X V : ISet) (s : ℤ) := pair (bins X s) (bins V s) - hits X V V 0

theorem loss_part (X : ISet) {p q s : ℤ} (hop : Opp p q) (hs : Turn s) :
    loss X (slice X 2 p) s ≤ missing X := by
  rw [loss, missing_eq X hs, both_parts X X X hop (by decide)]
  have he : pair (bins X s) (bins X s) = pair (bins X s) (bins (slice X 2 p) s) +
      pair (bins X s) (bins (slice X 2 q) s) := by
    rw [(parities X hop).bins_add s]
    simp only [pair, Pi.add_apply]
    ring
  rw [he]
  linarith only [unshifted_cap X (slice X 2 q) (slice X 2 q) hs]

def residue (s : ℤ) : Fin 3 → ℤ := ![0,s,3-s]

theorem bins_at (X : ISet) (s : ℤ) (i : Fin 3) : bins X s i = wt (slice X 3 (residue s i)) := by
  fin_cases i <;> rfl

theorem loss_one (X V : ISet) {s : ℤ} (hs : Turn s) (i : Fin 3) :
    bins X s i * bins V s i -
      hits (slice X 3 (residue s i)) V (slice V 3 (residue s i)) 0 ≤ loss X V s := by
  have hc (j : Fin 3) : hits (slice X 3 (residue s j)) V (slice V 3 (residue s j)) 0 ≤
      bins X s j * bins V s j := by rw [bins_at, bins_at]; exact cap_ends _ _ _ _
  rw [loss, pair, equal_thirds X V V hs]
  have e0 : residue s 0 = 0 := rfl
  have e1 : residue s 1 = s := rfl
  have e2 : residue s 2 = 3-s := rfl
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0,e1,e2] <;>
    linarith only [h0,h1,h2]

/-- At the indicated scale, a trit a little above average forces many
missing pairs, unless the corresponding last-endpoint class is tiny. -/
theorem one_price (X V : ISet) {s : ℤ} (hs : Turn s) (i : Fin 3)
    {r : ℝ} (hr : 0 ≤ r) (ha : r ≤ bins X s i) (hc : r ≤ bins V s i) :
    r*(bins X s i + bins V s i - wt V - r) ≤ loss X V s + 1/4 := by
  have hl := loss_one X V hs i
  rw [bins_at] at ha hc
  have hp := priced _ V _ 0 hr ha hc
  rw [bins_at X, bins_at V] at hl ⊢
  linarith only [hp,hl]

theorem six_lower (X : ISet) {s p q : ℤ} (hs : Turn s) (hop : Opp p q)
    (hw : (10:ℝ)^22 ≤ wt X) (hm : missing X ≤ 1000000*wt X)
    (h : 36*wt X ≤ 100*wt (slice X 2 p))
    (hu : ∀ i, 332*wt X ≤ 1000*bins X s i) (i : Fin 3) :
    wt X/100 ≤ bins (slice X 2 p) s i := by
  let V := slice X 2 q
  have he : bins X s i = bins (slice X 2 p) s i + bins V s i :=
    congrFun ((parities X hop).bins_add s) i
  have hh : wt X = wt (slice X 2 p) + wt V := (parities X hop).weight
  by_contra! hf
  have hl := one_price X V hs i (show 0 ≤ wt X/200 by linarith only [hw])
    (by linarith only [hu i,hw]) (by linarith only [hu i,he,hf,hw])
  have hg : wt X/200 ≤ bins X s i + bins V s i - wt V - wt X/200 := by
    linarith only [hu i,he,hf,h,hh,hw]
  have hc := mul_le_mul_of_nonneg_left hg (show 0 ≤ wt X/200 by linarith only [hw])
  have hn := mul_le_mul_of_nonneg_left hw (wt_nonneg X)
  linarith only [hc,hl,hn,hw,hm,loss_part X hop.rev hs]

end

end TruthMines.Results.AffineTriples
