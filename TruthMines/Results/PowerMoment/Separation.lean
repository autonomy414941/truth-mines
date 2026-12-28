module

public import TruthMines.Results.PowerMoment.Spacing

/-! # At most two primitive triples per sector and color -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

structure On (B a b c : ℕ) (x : Triple) : Prop where
  box : Box B x
  prim : Primitive x
  eq : Conic a b c x

variable {B a b c U : ℕ} {x y z : Triple}

lemma volume_lower (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : On B a b c x) (hy : On B a b c y) (hz : On B a b c z)
    (e : x ≠ y) (f : x ≠ z) (g : y ≠ z) (hd : good (a*b*c) ∣ (vol x y z).natAbs) :
    √((a*b*c:ℕ):ℝ)*good (a*b*c) ≤
      4 * |arc a b c x-arc a b c y| * |arc a b c y-arc a b c z| *
        |arc a b c x-arc a b c z| * leg c (x 2) * leg c (y 2) * leg c (z 2) := by
  have tx := leg_pos hc (hx.box 2).1
  have ty := leg_pos hc (hy.box 2).1
  have tz := leg_pos hc (hz.box 2).1
  have d := conic_det hb hc hx.box hx.eq hy.box hy.eq hz.box hz.eq
  have hxy := sub_ne_zero.mpr (mt (arc_inj ha hb hc hx.box hx.prim hx.eq hy.box hy.prim hy.eq) e)
  have hxz := sub_ne_zero.mpr (mt (arc_inj ha hb hc hx.box hx.prim hx.eq hz.box hz.prim hz.eq) f)
  have hyz := sub_ne_zero.mpr (mt (arc_inj ha hb hc hy.box hy.prim hy.eq hz.box hz.prim hz.eq) g)
  have hn : vol x y z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero,mul_zero,zero_mul] at d
    exact (by positivity : 4 * (arc a b c x-arc a b c y) * (arc a b c y-arc a b c z) *
      (arc a b c x-arc a b c z) * leg c (x 2) * leg c (y 2) * leg c (z 2) ≠ 0) d.symm
  have hi : (good (a*b*c):ℝ) ≤ |(vol x y z:ℝ)| := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)
    simpa using hu
  have ht := congrArg (fun r : ℝ => |r|) d
  have hw : 1 ≤ weight a b c x * weight a b c y * weight a b c z :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (weight_ge _ _ _ _) (weight_ge _ _ _ _)) (weight_ge _ _ _ _)
  rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity),← Nat.cast_mul,← Nat.cast_mul] at ht
  simp only [abs_mul,abs_of_pos tx,abs_of_pos ty,abs_of_pos tz,show |(4:ℝ)|=4 by norm_num,
    abs_of_nonneg (sqrt_nonneg _)] at ht
  rw [← ht,← abs_mul (weight a b c x) (weight a b c y),← abs_mul (weight a b c x * weight a b c y) (weight a b c z)]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (hw.trans (le_abs_self _)))
  exact mul_le_mul_of_nonneg_left hi (by positivity)

lemma leg_le (hc : c ≤ U) (h : Box B x) : leg c (x 2) ≤ √(U:ℝ) * B := by
  unfold leg
  gcongr
  exact (h 2).2

end PowerMoment
