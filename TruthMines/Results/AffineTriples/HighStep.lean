module

public import TruthMines.Results.AffineTriples.PaidPair
public import TruthMines.Results.AffineTriples.ParityGap

/-! # The high-price step of the integer induction -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

set_option maxHeartbeats 600000 in
private theorem high_numeric {x y W Z z G D D₁ D₂ E F R I : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hw : x+y = W) (hz : 1 ≤ Z) (hl : 3*x ≤ 2*(W-Z))
    (hzz : z ≤ Z) (hz0 : 0 ≤ z)
    (bl : -D/2 ≤ 100*W-25) (bc : -D/2 ≤ ceiling)
    (h₁ : -D₁/2 ≤ 100*x-25) (h₂ : -D₂/2 ≤ 100*y-25)
    (hg : D₁+D₂+2*G ≤ D)
    (hf : Charge y z F) (hF : F = I - (2*y*z-z^2) - D₂/2)
    (hE : E ≤ R + I - (2*W*z-z^2) - D/2 - (Z-z)*(2*W-Z-z-3*x))
    (cap : R ≤ 3*x*z)
    (gateH : G ≤ x*W/1000000 → R+I ≤ 2*W*z-z^2-W*z/500000+9/4)
    (alt : R ≤ 2*x*z + G - x*z/1000000 + 9/2 ∨
      R+I ≤ 2*W*z-z^2+max 0 G - z^2/1000000 + 9) :
    Charge W Z E ∧ ((10:ℝ)^80 ≤ W → E ≤ -(10:ℝ)^60) := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hw0 : 0 ≤ W := by linarith only [hx,hxy,hw]
  have hf' := Charge.bounded (hx0.trans hxy) hz0 hf
  unfold ceiling at hf' bc
  have hcross : W*z = x*z+y*z := by rw [← hw]; ring
  rcases le_total W (2000000*z) with h | h
  · have hs : 0 ≤ (Z-z)*(2*W-Z-z-3*x) :=
      mul_nonneg (sub_nonneg.mpr hzz) (by linarith only [hl,hzz])
    rcases alt with hm | hm
    · have hp : E ≤ F + 100*x - 20 - x*z/1000000 := by
        linarith only [hE,hs,hm,hF,hcross,hg,h₁]
      refine ⟨Charge.inherit_large hx hxy hw h hf hp, fun hw' => ?_⟩
      have hh := mul_le_mul_of_nonneg_right hx hw0
      linarith only [hp,hf',hw',hh,mul_le_mul_of_nonneg_left h hx0,
        mul_le_mul_of_nonneg_left hw' hx0]
    · have hmax : max 0 G - D/2 ≤ 100*W-25 := by
        rcases max_choice 0 G with he | he
        · rw [he]; linarith only [bl]
        · rw [he]; linarith only [hg,h₁,h₂,hw]
      have hsq := pow_le_pow_left₀ hw0 h 2
      have hp : E ≤ 100*W-W^2/4000000000000000000 := by
        linarith only [hE,hs,hm,hmax,hsq]
      refine ⟨Charge.quadratic hp,fun hw' => ?_⟩
      linarith only [hp, hw', mul_le_mul_of_nonneg_left hw' hw0]
  · have hs : W*(Z-z)/5 ≤ (Z-z)*(2*W-Z-z-3*x) := by
      have hh : W/5 ≤ 2*W-Z-z-3*x := by linarith only [hl,hx,hxy,hw,h]
      linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hzz)]
    rcases le_total G (x*W/1000000) with hp | hp
    · have h' : E ≤ -D/2 - W*Z/1000000 + 9/4 := by
        linarith only [hE,hs,gateH hp,mul_nonneg hw0 hz0,mul_nonneg hw0 (sub_nonneg.mpr hzz)]
      refine ⟨Charge.tiny hw0 hz bl bc h', fun hw' => ?_⟩
      linarith only [h',hw',bc,mul_le_mul_of_nonneg_left hz hw0]
    · have h' : E ≤ F + 100*x - 20 - x*W/2000000 - W*(Z-z)/5 := by
        linarith only [hE,hs,hF,cap,hcross,hg,h₁,hp,mul_le_mul_of_nonneg_left h hx0]
      refine ⟨Charge.inherit_small hx hxy hw hzz (by linarith only [hz0,h]) hf h', fun hw' => ?_⟩
      linarith only [h',hf',hw',mul_le_mul_of_nonneg_left hw' hx0,
        mul_le_mul_of_nonneg_right hx hw0,mul_nonneg hw0 (sub_nonneg.mpr hzz)]

theorem high_step {X Y : ISet} {p q s d : ℤ} (hop : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 1 ≤ wt (slice X 2 p)) (hxy : wt (slice X 2 p) ≤ wt (slice X 2 q))
    (hz : 1 ≤ wt Y) (hl : 3 * wt (slice X 2 p) ≤ 2*(wt X - wt Y))
    (hD : GoodD X) (h₁ : GoodD (slice X 2 p)) (h₂ : GoodD (slice X 2 q))
    (hf : GoodE (slice X 2 q) (slice Y 2 q) d) :
    GoodE X Y d ∧ ((10:ℝ)^80 ≤ wt X → extra X Y d ≤ -(10:ℝ)^60) := by
  let A := slice X 2 p
  let B := slice X 2 q
  let U := slice Y 2 p
  let V := slice Y 2 q
  let G := gap (bins A s) (bins B s) (wt A) (wt B)
  have P : Parts X A B := parities X hop
  have Q : Parts Y U V := parities Y hop
  have hzz : wt V ≤ wt Y := by rw [Q.weight]; exact le_add_of_nonneg_left (wt_nonneg U)
  have hzy : wt V ≤ wt B := by linarith only [hl, P.weight,hzz,hx]
  have hzw : wt Y ≤ wt X := by linarith only [hl,hx]
  have hxa : 0 < wt A := by exact lt_of_lt_of_le zero_lt_one hx
  have ha : A.Nonempty := card_pos.mp (by exact_mod_cast (show 0 < (A.card:ℝ) from hxa))
  have hb : B.Nonempty := card_pos.mp (by exact_mod_cast
    (show 0 < (B.card:ℝ) from hxa.trans_le hxy))
  have hn : X.Nonempty := by
    obtain ⟨a,h⟩ := ha
    exact ⟨a,(P.mem a).mpr (.inl h)⟩
  have hsum : 3 * hits X V B d = 3 * hits A V B d + 3 * hits B V B d := by
    rw [P.left, mul_add]
  refine high_numeric (G := G) (R := 3 * hits A V B d) (I := 3 * hits B V B d)
    hx hxy P.weight.symm hz hl hzz (wt_nonneg V) (hD.2 hn) hD.1 (h₁.2 ha)
    (h₂.2 hb) (parity_gap X hop hs) hf ?_ ?_ ?_ ?_ ?_
  · rw [extra,budget_small hzy]
  · rw [extra,budget_small hzw,both_parts X Y X hop (by omega)]
    have hu := cap_last X U A d
    have e : wt U * wt A = (wt Y-wt V) * wt A := by rw [Q.weight]; ring
    linarith only [hsum,hu,e]
  · linarith only [cap_first A V B d]
  · intro hg
    have g := strong_gate (bins_nn A s) (bins_nn B s) (bins_tot A hs) (bins_tot B hs)
      hxa hxy (wt_nonneg V) hzy (by rw [← P.weight]; exact hg)
    rw [← P.weight, ← P.bins_add s] at g
    linarith only [g,hsum,shifted_area X V B hs hd]
  · rw [P.weight]
    exact mixed_alt (parity_slice X p) (parity_slice X q) (parity_slice Y q) hop hs hd he
      hxa hxy hzy

end TruthMines.Results.AffineTriples
