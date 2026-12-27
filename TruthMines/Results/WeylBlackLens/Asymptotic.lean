module

public import TruthMines.Results.WeylBlackLens.EndPotentials
public import TruthMines.Results.WeylBlackLens.Tip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leading behavior of the scaled norm on the infinite axes
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

theorem Rod.flat_gap {w : Weyl} {S : Finset ℝ} {j : Rod} {x : ℝ} {d : End}
    (hw : w.Vacuum S) (h : j.Regular w x) (hc : j.c = d.unit) :
    j.gap w x = (w.g (0,x) 0 d.other.index)^2 -
      w.g (0,x) 0 0 * w.g (0,x) d.other.index d.other.index := by
  have hs : IsSymm (w.g (0,x)) := hw.symmetry _ le_rfl
  have he := det_axis h
  rw [det_fin_three] at he
  rw [gap,hc]
  cases d <;>
    norm_num [det_fin_three,End.unit,End.index,End.other,Pi.single_apply,vecMulVec_apply] <;>
    rw [hs.apply 0 1,hs.apply 0 2] at he ⊢ <;> linear_combination -he

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods}

theorem b_time (h : Exterior w c e) (d : End) :
    Tendsto (fun x => (c.outer d).b (d.height e.h x) 0) atTop (𝓝 0) := by
  cases d
  · simpa [Line.atEnd,End.sign,End.height,sub_eq_add_neg] using! (h.regular.gauge e.h).left
  · simpa [Line.atEnd,End.sign,End.height] using! (h.regular.gauge 0).right

theorem b_sublinear (h : Exterior w c e) (d : End) (i : Fin 3) :
    Tendsto (fun x => (c.outer d).b (d.height e.h x) i / x) atTop (𝓝 0) := by
  by_cases hi : i = d.index
  · subst i
    apply (spectralConst 1).congr'
    filter_upwards [h.far_outer d] with x hx
    rw [Rod.axis_potential hx.2.dual (h.regular.endFrame d).1]
  cases d
  · simpa [Line.atEnd,End.sign,End.height,sub_eq_add_neg] using!
      h.regular.toRaw.sublinear e.h .left hi
  · simpa [Line.atEnd,End.sign,End.height] using! h.regular.toRaw.sublinear 0 .right hi

theorem gap_far (h : Exterior w c e) (d : End) :
    Tendsto (fun x => (c.outer d).gap w (d.height e.h x) / x) atTop (𝓝 1) := by
  have hg := ((h.falloff d).drag.pow 2).div_atTop (tendsto_id (α := ℝ) (x := atTop))
  have ht := hg.sub ((h.falloff d).clock.mul (h.falloff d).angle)
  norm_num at ht
  apply ht.congr'
  filter_upwards [h.far_outer d] with x hx
  rw [Rod.flat_gap h.regular.vac hx.2 (h.regular.endFrame d).2,sub_div,mul_div_assoc]

theorem scale_far (h : Exterior w c e) (d : End) :
    Tendsto (fun x => x * (c.outer d).scale (d.height e.h x)) atTop (𝓝 1) := by
  simpa only [inv_one] using scale_of_loss (f := d.height e.h) (g := fun x => x)
    h.regular.vac ((h.far_outer d).mono fun _ hx => hx.2) one_ne_zero (h.gap_far d)

theorem scale_zero (h : Exterior w c e) (d : End) :
    Tendsto (fun x => (c.outer d).scale (d.height e.h x)) atTop (𝓝 0) :=
  divide_growth (f := fun x => (c.outer d).scale (d.height e.h x)) (h.scale_far d)

theorem b_column (h : Exterior w c e) (d : End) (i : Fin 3) :
    ∀ᶠ x in atTop, spectral c e d x (d.labels i) 2 =
      (c.outer d).scale (d.height e.h x) * (c.outer d).b (d.height e.h x) i := by
  have he := d.labels_invol i
  filter_upwards [h.far_outer d] with x hx
  have hn := (h.regular.endFrame d).1
  simp only [hx.1,End.view,submatrix_apply,he,End.axis_label,Rod.value,Matrix.add_apply,
    Matrix.neg_apply,Matrix.smul_apply,vecMulVec_apply,Rod.axis_component hx.2 hn,
    Rod.axis_potential hx.2.dual hn,neg_zero,zero_add,mul_one,smul_eq_mul]

/-- Each separate potential converges. The flat pairing by itself
could only have determined the difference of the angular offsets. -/
theorem b_far (h : Exterior w c e) (d : End) (i : Fin 3) :
    ∃ a, Tendsto (fun x => (c.outer d).b (d.height e.h x) i) atTop (𝓝 a) := by
  have ht := (h.scale_far d).mul (h.b_sublinear d i)
  rw [mul_zero] at ht
  have ha : Tendsto (fun x => spectral c e d x (d.labels i) 2) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [h.b_column d i,eventually_gt_atTop 0] with x hx hh
    rw [hx]
    field_simp
  obtain ⟨a,hu⟩ := partial_limit (h.rational d (d.labels i) 2) (h.horizon_zero d) ha
  have he := hu.div (h.scale_far d) one_ne_zero
  rw [div_one] at he
  refine ⟨a,he.congr' ?_⟩
  filter_upwards [h.b_column d i,(h.scale_far d).eventually_ne one_ne_zero] with x hx hh
  rw [Pi.div_apply,hx,← mul_assoc,mul_div_cancel_left₀ _ hh]

end Exterior

end

/-! ## The axis entry and the constant term of the free norm -/

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods}

theorem far_dyad (h : Exterior w c e) (d : End) (i j : Fin 3) :
    Tendsto (fun x => (c.outer d).scale (d.height e.h x) *
      ((c.outer d).b (d.height e.h x) i * (c.outer d).b (d.height e.h x) j))
      atTop (𝓝 0) := by
  obtain ⟨_,hi⟩ := h.b_far d i
  obtain ⟨_,hj⟩ := h.b_far d j
  simpa only [zero_mul] using! (h.scale_zero d).mul (hi.mul hj)

theorem flat_deviation (h : Exterior w c e) (d : End) (i j : Fin 3) :
    Tendsto (fun x => spectral c e d x i j +
      w.g (0,d.height e.h x) (d.labels i) (d.labels j)) atTop (𝓝 0) := by
  apply (h.far_dyad d (d.labels i) (d.labels j)).congr'
  filter_upwards [h.far_outer d] with x hx
  simp only [hx.1,End.view,submatrix_apply,Rod.value,Matrix.add_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  ring

theorem axis (h : Exterior w c e) (d : End) :
    Tendsto (fun x => x*spectral c e d x 2 2) atTop (𝓝 1) := by
  apply (h.scale_far d).congr'
  filter_upwards [h.far_outer d] with x hx
  rw [hx.1,Rod.axis_entry hx.2 (h.regular.endFrame d).1]

/-- The O(1) term in the free norm has a limit even if only the
leading coefficient of the norm was specified at spatial infinity. -/
theorem free_limit (h : Exterior w c e) (d : End) :
    Tendsto (fun x => spectral c e d x 1 1 + x) atTop (𝓝 (d.chain e).offset) := by
  have hc : Clears (d.cuts e) e.h (fun x => x) := by
    simpa using Clears.linear (d.cuts e) e.h 1 0
  have hd := h.flat_deviation d 1 1
  simp only [End.free_label] at hd
  have ht : Tendsto (fun x => (spectral c e d x 1 1+x)/x) atTop (𝓝 0) := by
    have hh := (hd.div_atTop tendsto_id).sub ((h.falloff d).angle.sub_const 1)
    rw [sub_self,sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [id_eq]
    field_simp
    ring
  obtain ⟨b,hb⟩ := sublinear ((h.rational d 1 1).add hc) (h.horizon_zero d) ht
  have hg : Tendsto (fun x => x - w.g (0,d.height e.h x) d.other.index d.other.index)
      atTop (𝓝 b) := by
    have hh := hb.sub hd
    rw [sub_zero] at hh
    apply hh.congr
    intro x
    ring
  rw [(h.falloff d).offset,hg.limUnder_eq]
  exact hb

end Exterior

/-! ## First moments in the reflected coordinate -/

/-- A decaying entry has opposite first moments at the two ends.
This works also with a double pole at the marked point. -/
theorem reflected_moment {S : Finset ℝ} {f : ℝ → ℝ} {h a : ℝ}
    (hf : Clears S h f) (hs : 0 ∈ S)
    (ht : Tendsto (fun x => x*f x) atTop (𝓝 a)) :
    Tendsto (fun x => x*f (h-x)) atTop (𝓝 (-a)) := by
  obtain ⟨r,c,_,hr⟩ := hf.fractions hs (divide_growth ht)
  have hx := spectralSum (s := S) (fun x => x) (c := r) (b := fun i _ => r i)
    (fun i _ => tendsto_const_nhds)
  have he : a = ∑ i ∈ S, r i := by
    have hu := hx.add (spectralConst c)
    rw [add_zero] at hu
    apply tendsto_nhds_unique ht (hu.congr' _)
    filter_upwards [Clears.avoid S _ eventually_ne_atTop,eventually_gt_atTop (0:ℝ)] with x hx hh
    rw [hr _ hx,mul_add]
    have := hh.ne'
    field_simp
  have hy := spectralSum (s := S) (fun i => h-i) (c := r) (b := fun i _ => r i)
    (fun i _ => tendsto_const_nhds)
  have hz := (spectralRatio h).pow 2 |>.mul (spectralConst c)
  have hu := hy.neg.add hz
  rw [he]
  rw [mul_zero,add_zero] at hu
  apply hu.congr'
  have hb : Tendsto (fun x => h-x) atTop atBot := End.left.to_infinity h
  filter_upwards [hb.eventually (Clears.avoid S _ eventually_ne_atBot),
    eventually_gt_atTop (0:ℝ),eventually_gt_atTop h] with x hx hh hg
  have hn : h-x ≠ 0 := sub_ne_zero.mpr hg.ne
  have hn' := hh.ne'
  have he' : x-h ≠ 0 := sub_ne_zero.mpr hg.ne'
  rw [hr _ hx,mul_add,← mul_neg,← Finset.sum_neg_distrib]
  congr 1
  · apply congrArg (x * ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [← div_neg,show -(x-(h-i)) = h-x-i by ring]
  · rw [show h-x = -(x-h) by ring,neg_sq]
    field_simp

end

end TruthMines.Results.WeylBlackLens
