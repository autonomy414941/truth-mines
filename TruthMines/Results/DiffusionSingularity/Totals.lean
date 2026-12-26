module

public import TruthMines.Results.DiffusionSingularity.Box

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Form

def up : Form := K 2 + Z
def down : Form := K 16 - K 11*Z
def surplus : R := (K 1).residual 1 + up.residual 12 + down.residual 1

namespace Box
variable {P : Cone Coord} (B : Box P)

include B

lemma up_bound : P.Bound up.val 1 4 := by
  apply ((P.bound_self 2).add B.hz).weaken <;> norm_num

lemma down_bound : P.Bound down.val 4 17 := by
  apply ((P.bound_self 16).sub (B.hz.scale (show (0:ℝ) ≤ 11 by norm_num))).weaken <;> norm_num

lemma double_z : P.Bound (C 2*z-1) (-11/10) (11/10) := by
  apply ((B.hz.scale (show (0:ℝ) ≤ 2 by norm_num)).sub (P.bound_self 1)).weaken <;> norm_num

lemma weighted_bound : P.Bound weighted.val (1/2) 25 := by
  have he : P.Bound (a*(C 2*z-1)) (-1/10) (1/10) := by
    apply B.ha.mul B.double_z <;> norm_num
  rw [weighted_val,show 1+a-C 2*a*z = 1-a*(C 2*z-1) by ring]
  apply (((P.bound_self 1).sub he).add (B.hw.scale (show (0:ℝ) ≤ 8 by norm_num))).weaken
    <;> norm_num

private lemma main_term : P.Bound (c + C 8*w) (5/8) 18 := by
  have he : P.Bound (v*(1+z)) (-1/4) 6 := by
    apply B.hv.mul ((P.bound_self 1).add B.hz) <;> norm_num
  refine ⟨?_,?_,by norm_num⟩
  · apply P.of_ring (P.add he.lo (P.scale (show (0:ℝ) ≤ 8 by norm_num) B.hwedge))
    intro i
    simp only [c,h,gap,wedge,Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, c_apply]
    ring
  · exact P.upper (B.hc.add (B.hw.scale (show (0:ℝ) ≤ 8 by norm_num))).hi (by norm_num)

lemma total_bound : P.Bound total.val (1/2) 25 := by
  have h₁ : P.Bound (c*(C 2*z-1)) (-3) 3 := by apply B.hc.mul B.double_z <;> norm_num
  have h₂ : P.Bound ((1+a)*z) (-1) 2 := by
    apply ((P.bound_self 1).add B.ha).mul B.hz <;> norm_num
  have h₃ : P.Bound (b*(1-a+C 2*(1+a)*z)) (-15) 15 := by
    rw [mul_assoc (C 2) (1+a)]
    apply B.hb.mul (((P.bound_self 1).sub B.ha).add
      (h₂.scale (show (0:ℝ) ≤ 2 by norm_num))) <;> norm_num
  have he : P.Bound (a*(c*(C 2*z-1) - b*(1-a+C 2*(1+a)*z))) (-1/10) (1/10) := by
    apply B.ha.mul (h₁.sub h₃) <;> norm_num
  rw [total_val,show c*(1-a+C 2*a*z)-a*b*(1-a+C 2*(1+a)*z) + C 8*w =
    (c + C 8*w) + a*(c*(C 2*z-1) - b*(1-a+C 2*(1+a)*z)) by ring]
  apply (B.main_term.add he).weaken <;> norm_num

lemma base_bound {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 12) :
    P.Bound (base d) (-1/1000) (1/1000) := by
  have hb : P.Bound ((1+a)*b) (-2) 4 := by
    apply ((P.bound_self 1).add B.ha).mul B.hb <;> norm_num
  have he : P.Bound (1+C d*c-C d*(1+a)*b) (-100) 100 := by
    rw [mul_assoc (C d) (1+a)]
    apply (((P.bound_self 1).add (B.hc.scale hd)).sub (hb.scale hd)).weaken <;> linarith
  apply B.ha.mul he <;> norm_num

private lemma lead : P.Bound (gap*(C 9-C 4*z-v*z*(C 2*z-1))) (-1/4) 20 := by
  have h₁ : P.Bound (v*z) (-1) (5/2) := by apply B.hv.mul B.hz <;> norm_num
  have h₂ : P.Bound (v*z*(C 2*z-1)) (-3) 3 := by apply h₁.mul B.double_z <;> norm_num
  apply B.hgap.mul (((P.bound_self 9).sub
    (B.hz.scale (show (0:ℝ) ≤ 4 by norm_num))).sub h₂) <;> norm_num

/-- The two driving profiles provide a uniform strictly positive
net rate, even after extending the region to certify positivity. -/
theorem surplus_bound : P.Bound surplus (1/2) 25 := by
  have h₁ : P.Bound (up.val*base 12) (-1/100) (1/100) := by
    apply B.up_bound.mul (B.base_bound (by norm_num) le_rfl) <;> norm_num
  have h₂ : P.Bound (down.val*base 1) (-1/10) (1/10) := by
    apply B.down_bound.mul (B.base_bound zero_le_one (by norm_num)) <;> norm_num
  have h₃ : P.Bound (z*b) (-4) 4 := by apply B.hz.mul B.hb <;> norm_num
  have h₄ : P.Bound (a*(z*b)) (-1/1000) (1/1000) := by apply B.ha.mul h₃ <;> norm_num
  have he : surplus = base 1 + up.val*base 12 + down.val*base 1 + C 1 +
      gap*(C 9-C 4*z-v*z*(C 2*z-1)) - C 2*(a*(z*b)) := by
    unfold surplus up down
    rw [residual_add,residual_sub,residual_scale,for_const,for_const,for_const,for_Z,for_Z]
    ext i
    simp only [val_add,val_mul,val_K,val_Z,val_sub,drift,b,c,h,gap,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, c_apply, Pi.zero_apply]
    ring
  rw [he]
  apply ((((((B.base_bound zero_le_one (by norm_num)).add h₁).add h₂).add
    (P.bound_self 1)).add B.lead).sub (h₄.scale (show (0:ℝ) ≤ 2 by norm_num))).weaken
    <;> norm_num

end Box

end TruthMines.Results.DiffusionSingularity
