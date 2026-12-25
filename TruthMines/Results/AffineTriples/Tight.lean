module

public import TruthMines.Results.AffineTriples.Induction
public import TruthMines.Results.AffineTriples.SharpPrice

/-! # Shifted estimates on the scale of a single copy -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

/-- The witness may be a rescaling of the original set after repeated
halving. Its size and defect stay fixed. -/
def Tight (X Y : ISet) (d : ℤ) : Prop :=
  extra X Y d ≤ -(10:ℝ)^60 ∨
    (wt X ≤ 2*wt Y ∧ ∃ U : ISet, wt U = wt X ∧ defect U = defect X ∧
      extra X Y d ≤ 1 - 3*missing U/2)

theorem Tight.unit {X Y : ISet} {d : ℤ} (h : Tight X Y d) : extra X Y d ≤ 1 := by
  rcases h with h | ⟨_,U,_,_,hu⟩
  · linarith only [h]
  · linarith only [hu,missing_nonneg U]

theorem Tight.transfer {X Y A B : ISet} {d e : ℤ} (h : Tight A B e) (hw : wt A = wt X)
    (hz : wt B ≤ wt Y) (hd : defect A = defect X) (he : extra X Y d ≤ extra A B e) :
    Tight X Y d := by
  rcases h with h | ⟨hg,U,hu,hv,hm⟩
  · exact Or.inl (he.trans h)
  · exact Or.inr ⟨by linarith only [hw,hz,hg],U,hu.trans hw,hv.trans hd,he.trans hm⟩

private theorem exclude_small {X Y : ISet} {p q s d : ℤ} (hop : Opp p q) (hs : Turn s)
    (hw : (10:ℝ)^80 ≤ wt X) (hd : d%3 = s)
    (hx : 1 ≤ wt (slice X 2 p)) (hz : wt Y ≤ wt X)
    (hl : 2*(wt X - wt Y) ≤ 3 * wt (slice X 2 p))
    (hm : missing X ≤ 1000000*wt X) (hn : -(10:ℝ)^60 ≤ extra X Y d)
    (hu : ∀ i, 332*wt X ≤ 1000*bins X s i) :
    36*wt X ≤ 100*wt (slice X 2 p) := by
  by_contra! h
  have P := parities X hop
  have hc := costly_minority (bins_nn _ s) (bins_tot _ hs) (bins_tot _ hs)
    P.weight.symm h.le (by rw [← P.bins_add s]; exact hu)
  have ha := (estimates (slice X 2 p)).1
  have hb := (estimates (slice X 2 q)).1
  have hm' := minority_size X hs hop (by linarith only [hw]) hm hu h.le ha hb
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hz)
    (show wt X-wt Y ≤ 60000000 by linarith only [hl,hm']) 2
  have H := extra_direct X Y (d := d) (by unfold Turn at hs; omega)
  rw [max_eq_left (sub_nonneg.mpr hz)] at H
  have ha' := ha.1
  have hb' := hb.1
  unfold ceiling at ha' hb'
  linarith only [hc,parity_gap X hop hs,ha',hb',hw,hsq,hn,H,deficit_cap X,
    mul_le_mul_of_nonneg_right hx (wt_nonneg X)]

theorem tight_low {X Y : ISet} {p q s d : ℤ} (hop : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hw : (10:ℝ)^80 ≤ wt X) (hy : Y.Nonempty)
    (hx : 1 ≤ wt (slice X 2 p)) (hxy : wt (slice X 2 p) ≤ wt (slice X 2 q))
    (hz : wt Y ≤ wt X) (hl : 2*(wt X - wt Y) ≤ 3 * wt (slice X 2 p)) :
    Tight X Y d := by
  rcases le_total (extra X Y d) (-(10:ℝ)^60) with hn | hn
  · exact Or.inl hn
  have hD := (estimates X).1
  have hr := low_rough hop hs hd he hx hxy hz hl hD (estimates _).1 (estimates _).1
  have sq : (wt X-wt Y)^2 ≤ 1000000*wt X := by linarith only [hr,hn,hw]
  have hY : wt X ≤ 2*wt Y := by
    by_contra! h
    linarith only [sq,hw,pow_le_pow_left₀ (wt_nonneg X)
      (show wt X ≤ 2*(wt X-wt Y) by linarith only [h]) 2,
      mul_le_mul_of_nonneg_left hw (wt_nonneg X)]
  have he' : d%2 = 0 := by omega
  have hc := extra_direct X Y (d := d) (by unfold Turn at hs; omega)
  rw [max_eq_left (sub_nonneg.mpr hz)] at hc
  have hm : missing X ≤ 1000000*wt X := by linarith only [sq,hc,hn,hw]
  have hsiz : (10:ℝ)^22 ≤ wt X := by linarith only [hw]
  have hu := trit_large hs hsiz hm hD
  have hp := exclude_small hop hs hw hd hx hz hl hm hn hu
  have hq : 36*wt X ≤ 100*wt (slice X 2 q) := by linarith only [hp,hxy]
  exact Or.inr ⟨hY,X,rfl,rfl,sharp_price hs hd he' hy hz
    (both_of_large X hs hop hsiz hm hu hp hq)
    (even_close X Y hs hd hop he' hz hsiz hm hu hp hq sq)⟩

end TruthMines.Results.AffineTriples
