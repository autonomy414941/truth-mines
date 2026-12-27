module

public import TruthMines.Core.MeasureTheory.GaugeTheory.AdaptiveSecant
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A finite grid from the endpoint change of slope

The points are uniformly spaced in a positive linear combination of the
coupling and the slope of the long pressure. The size bound is unchanged
by adding an arbitrary affine function to either pressure.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.AdaptiveSecant

open Set

private theorem cell_bound {B H n δ r u v : ℝ} (hB : 0 < B) (hH : 0 < H)
    (hn : 0 < n) (hr : 0 ≤ r) (hrb : r ≤ 2*B*H)
    (he : n*(B*u+H*v)=r) (hcost : B*H ≤ 4*δ*n^2) :
    u*v ≤ 4*δ := by
  have hp := mul_pos (mul_pos hB hH) (sq_pos_of_pos hn)
  have hsq : 4*(B*H*n^2)*(u*v) ≤ (2*B*H)^2 := by
    have h := pow_le_pow_left₀ hr hrb 2
    rw [← he] at h
    linarith only [h, sq_nonneg (n*(B*u-H*v))]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hsq, mul_le_mul_of_nonneg_left hcost (mul_pos hB hH).le]

theorem grid_exists {m : ℝ → ℝ} {a b B δ : ℝ} {n : ℕ}
    (hm : Monotone m) (hc : Continuous m) (hab : a < b) (hB : 0 < B)
    (hinc : m b - m a ≤ B) (hn : 0 < n) (hcost : B*(b-a) ≤ 4*δ*(n:ℝ)^2) :
    Nonempty (Grid m a b δ n) := by
  let g (y : ℝ) := B*(y-a)+(b-a)*(m y-m a)
  have hH := sub_pos.mpr hab
  have hgc : Continuous g := (continuous_const.mul (continuous_id.sub continuous_const)).add
    (continuous_const.mul (hc.sub continuous_const))
  have hgs : StrictMono g := by
    intro u v huv
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_right huv a) hB)
      (mul_le_mul_of_nonneg_left (sub_le_sub (hm huv.le) (le_refl (m a))) hH.le)
  have ha : g a = 0 := by simp [g]
  have hb : 0 < g b := ha ▸ hgs hab
  have hbd : g b ≤ 2*B*(b-a) := by
    dsimp [g]
    linarith only [mul_le_mul_of_nonneg_left hinc hH.le]
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let s : ℝ := g b / n
  have hs : 0 < s := div_pos hb hn'
  have he : (n:ℝ)*s=g b := mul_div_cancel₀ _ hn'.ne'
  have hx (i : ℕ) : ∃ x, i ≤ n → g x = (i:ℝ)*s := by
    by_cases hi : i ≤ n
    · have hh : (i:ℝ)*s ∈ Icc (g a) (g b) := by
        rw [ha]
        refine ⟨mul_nonneg (Nat.cast_nonneg i) hs.le, ?_⟩
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hs.le).trans he.le
      obtain ⟨x,_,h⟩ := intermediate_value_Icc hab.le hgc.continuousOn hh
      exact ⟨x,fun _ => h⟩
    · exact ⟨a, fun h => (hi h).elim⟩
  choose x hx using hx
  refine ⟨⟨x,hn,hgs.injective ?_,hgs.injective ?_,?_,?_⟩⟩
  · rw [hx 0 (Nat.zero_le _), ha, Nat.cast_zero, zero_mul]
  · rw [hx n le_rfl, he]
  · intro i hi
    apply hgs.lt_iff_lt.mp
    rw [hx i hi.le, hx (i+1) hi]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self _)) hs
  · intro i hi
    apply cell_bound hB hH hn' hb.le hbd _ hcost
    have hstep : g (x (i+1)) - g (x i) = s := by
      rw [hx i hi.le, hx (i+1) hi, Nat.cast_add, Nat.cast_one]
      ring
    have h := congrArg (fun z : ℝ => (n:ℝ)*z) hstep
    dsimp only [g] at h he ⊢
    linarith only [h, he]

end TruthMines.Core.MeasureTheory.GaugeTheory.AdaptiveSecant
