module

public import TruthMines.Results.AffineTriples.Defect
public import TruthMines.Results.AffineTriples.Parity
public import TruthMines.Results.AffineTriples.High
public import TruthMines.Results.AffineTriples.Gate

/-! # Separate estimates for the mixed and internal blocks -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

noncomputable section

private theorem two_wrap (u c d : Tri) (v w : ℝ) :
    wrap u d v + wrap u c w = mix u c d v w := by unfold wrap mix; ring

private theorem mix_comm (a c d : Tri) (v w : ℝ) :
    mix a c d v w = mix a d c w v := by unfold mix; ring

/-- Either order of the two bits in the middle class is allowed. -/
theorem mix_high {a b c d : Tri} {x y v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : b = c+d) (hax : tot a = x) (hby : tot b = y)
    (hx : 0 < x) (hxy : x ≤ y) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : v+w ≤ y) :
    mix a c d v w ≤ 2*x*(v+w) - x*(v+w)/1000000 + gap a b x y ∨
    mix a c d v w + mix b d c v w ≤
      2*(x+y)*(v+w) - (v+w)^2 - (v+w)^2/1000000 + max 0 (gap a b x y) := by
  have H : High := high phiFacts (gate phiFacts)
  have hy := hx.trans_le hxy
  rcases le_total w v with h | h
  · exact H ha hb hc hd hs hax hby hx.le hxy hy hw h hz
  have hs' : b = d+c := by rw [hs]; funext i; exact add_comm _ _
  have g := H ha hb hd hc hs' hax hby hx.le hxy hy hv h (by linarith only [hz])
  rwa [add_comm w v, mix_comm a d c, mix_comm b c d] at g

/-- If the minority gap is very small, the combined estimate retains a
term proportional to the product of the full mass and the middle mass. -/
theorem strong_gate {a b : Tri} {x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hax : tot a = x) (hby : tot b = y)
    (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) (hzy : z ≤ y)
    (hg : gap a b x y ≤ x*(x+y)/1000000) :
    wrap (a+b) b z ≤ 2*(x+y)*z - z^2 - (x+y)*z/500000 := by
  have h := GateClip.from_clipping phiFacts GateClip.estimate GateClip.combine ha hb hax hby
    hx hxy hz hzy (.inr (by linarith only [hg, mul_nonneg hx.le (add_nonneg hx.le (hx.le.trans hxy))]))
  rwa [max_eq_left (sub_nonpos.mpr hg), add_zero] at h

theorem mixed_area {A B V : ISet} {p q s d : ℤ}
    (pa : Parity A p) (pb : Parity B q) (pv : Parity V q) (hp : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0) :
    let a := bins A s
    let b := bins B s
    let c := bins (slice B 4 q) s
    let e := bins (slice B 4 (q+2)) s
    let v := wt (slice V 4 q)
    let w := wt (slice V 4 (q+2))
    3 * hits A V B d ≤ mix a c e v w + 9/2 ∧
    3 * hits B V B d ≤ mix b e c v w + 9/2 := by
  dsimp only
  rw [bits_ne B pa pv hp he, bits_equal B pb pv he, ← two_wrap, ← two_wrap]
  constructor
  · linarith only [shifted_area A (slice V 4 q) (slice B 4 (q+2)) hs hd,
      shifted_area A (slice V 4 (q+2)) (slice B 4 q) hs hd]
  · linarith only [shifted_area B (slice V 4 q) (slice B 4 q) hs hd,
      shifted_area B (slice V 4 (q+2)) (slice B 4 (q+2)) hs hd]

theorem mixed_alt {A B V : ISet} {p q s d : ℤ}
    (pa : Parity A p) (pb : Parity B q) (pv : Parity V q) (hp : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 0 < wt A) (hxy : wt A ≤ wt B) (hz : wt V ≤ wt B) :
    let G := gap (bins A s) (bins B s) (wt A) (wt B)
    3 * hits A V B d ≤ 2*wt A*wt V + G - wt A*wt V/1000000 + 9/2 ∨
    3 * hits A V B d + 3 * hits B V B d ≤
      2*(wt A+wt B)*wt V - wt V^2 + max 0 G - wt V^2/1000000 + 9 := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := mixed_area pa pb pv hp hs hd he
  have h := mix_high (bins_nn A s) (bins_nn B s) (bins_nn _ s) (bins_nn _ s)
    ((bits pb).bins_add s) (bins_tot A hs) (bins_tot B hs) hx hxy
    (wt_nonneg (slice V 4 q)) (wt_nonneg (slice V 4 (q+2))) ((bits pv).weight.ge.trans hz)
  rw [← (bits pv).weight] at h
  rcases h with h | h
  · left; linarith only [h, h₁]
  · right; linarith only [h, h₁, h₂]

end

end TruthMines.Results.AffineTriples
