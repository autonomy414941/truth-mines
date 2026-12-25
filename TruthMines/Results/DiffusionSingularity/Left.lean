module

public import TruthMines.Results.DiffusionSingularity.Auxiliaries
public import TruthMines.Results.DiffusionSingularity.Totals

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Form
namespace Aux
variable {P : Cone Coord} (B : Box P)

private def corr : R := c - C 2*(1+a)*b

include B

private lemma corr_bound : P.Bound corr (-10) 10 := by
  have he : P.Bound ((1+a)*b) (-2) 4 := by
    apply ((P.bound_self 1).add B.ha).mul B.hb <;> norm_num
  unfold corr
  rw [mul_assoc (C 2)]
  apply (B.hc.sub (he.scale (show (0:ℝ) ≤ 2 by norm_num))).weaken <;> norm_num

private lemma remove_bound : P.Bound (C 10000-base 512) 0 1000000000 := by
  have he : P.Bound ((1+a)*b) (-2) 4 := by
    apply ((P.bound_self 1).add B.ha).mul B.hb <;> norm_num
  have hf : P.Bound (base 512) (-1) 1 := by
    unfold base
    rw [mul_assoc (C 512) (1+a)]
    have hd := show (0:ℝ) ≤ 512 by norm_num
    apply B.ha.mul (((P.bound_self 1).add (B.hc.scale hd)).sub (he.scale hd)) <;> norm_num
  apply ((P.bound_self 10000).sub hf).weaken <;> norm_num

/-- At the artificial face Z = -1/64 the extended drift points
inward, with a large enough diffusivity. Control the rest by a
multiple of the defining linear polynomial. -/
private lemma source_bound :
    P.Bound (drift 512 + C 10000*(z+C (1/64))) 1 1000000000 := by
  have he : P.Bound (h*(C 2*z-1)) (-11/4) (11/4) := by
    apply B.hh.mul B.double_z <;> norm_num
  have hf : P.Bound (a*b) (-1/1000) (1/1000) := by apply B.ha.mul B.hb <;> norm_num
  have h₁ : P.Bound (C 8*(C (49/16) + h*(C 2*z-1) + C 2*(a*b)) - gap) 1 100 := by
    apply (((((P.bound_self _).add he).add
      (hf.scale (show (0:ℝ) ≤ 2 by norm_num))).scale
      (show (0:ℝ) ≤ 8 by norm_num)).sub B.hgap).weaken <;> norm_num
  have h₂ : P.Bound (C 9968+C 512*corr) 0 20000 := by
    apply ((P.bound_self _).add
      ((corr_bound B).scale (show (0:ℝ) ≤ 512 by norm_num))).weaken <;> norm_num
  have hid : drift 512 + C 10000*(z+C (1/64)) =
      (C 8*(C (49/16) + h*(C 2*z-1) + C 2*(a*b)) - gap) +
      (z+C (1/64))*(C 9968+C 512*corr) := by
    ext i
    simp only [drift,corr,c,b,gap,Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, c_apply, Pi.zero_apply]
    ring
  rw [hid]
  apply (h₁.add ((raw_bound B left).mul_nn h₂ le_rfl le_rfl)).weaken <;> norm_num

lemma left_ok : Test P left := by
  apply test_of_source B left _ (source_bound B) zero_lt_one (remove_bound B) le_rfl
  simp only [raw,diff,residual_add,for_const,for_Z,val_add,val_K,val_Z]
  ring

end Aux

end TruthMines.Results.DiffusionSingularity
