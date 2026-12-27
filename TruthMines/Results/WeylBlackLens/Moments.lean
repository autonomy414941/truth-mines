module

public import TruthMines.Results.WeylBlackLens.Asymptotic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leading time and angular moments from weak asymptotic flatness
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

theorem axis_zero (h : Exterior w c e) (d : End) (i : Fin 3) :
    Tendsto (fun x => spectral c e d x i 2) atTop (𝓝 0) := by
  apply (h.flat_deviation d i 2).congr'
  filter_upwards [h.far_outer d] with x hx
  rw [End.axis_label,Rod.axis_component hx.2 (h.regular.endFrame d).1,add_zero]

theorem transpose_limit (h : Exterior w c e) (d : End) {i j : Fin 3}
    (ht : Tendsto (fun x => spectral c e d x i j) atTop (𝓝 0)) :
    Tendsto (fun x => spectral c e d x j i) atTop (𝓝 0) := by
  apply ht.congr'
  filter_upwards [Clears.avoid (d.cuts e) _ eventually_ne_atTop] with x hx
  exact congrArg (fun M : Mat => M j i) (h.symmetric d hx)

theorem clock_limit (h : Exterior w c e) (d : End) :
    Tendsto (fun x => spectral c e d x 0 0) atTop (𝓝 1) := by
  have ht := h.flat_deviation d 0 0
  simp only [End.time_label] at ht
  simpa using! ht.sub (h.falloff d).clock

theorem drag_limit (h : Exterior w c e) (d : End) :
    Tendsto (fun x => spectral c e d x 0 1) atTop (𝓝 0) := by
  have ht := h.flat_deviation d 0 1
  simp only [End.time_label,End.free_label] at ht
  simpa using! ht.sub (h.falloff d).drag

def spin (c : Line) (e : Rods) (d : End) :=
  limUnder atTop (fun x => x*spectral c e d x 0 1)

/-- No angular momentum is specified at infinity. The first moment
exists by rational decay. -/
theorem spin_free (h : Exterior w c e) (d : End) :
    Tendsto (fun x => x*spectral c e d x 0 1) atTop (𝓝 (spin c e d)) := by
  obtain ⟨j,hj⟩ := partial_limit (h.rational d 0 1) (h.horizon_zero d) (h.drag_limit d)
  rwa [spin,hj.limUnder_eq]

theorem transverse_zero (h : Exterior w c e) (d : End) :
    Tendsto (fun x => x*spectral c e d x 0 2) atTop (𝓝 0) := by
  have ht := (h.scale_far d).mul (h.b_time d)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [h.far_outer d] with x hx
  have hn := (h.regular.endFrame d).1
  simp only [hx.1,End.view,submatrix_apply,End.time_label,End.axis_label,Rod.value,
    Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    Rod.axis_component hx.2 hn,Rod.axis_potential hx.2.dual hn]
  ring

def massCoeff (c : Line) (e : Rods) :=
  -limUnder atTop (fun x => x*(spectral c e .left x 0 0 - 1))

theorem mass_left (h : Exterior w c e) :
    Tendsto (fun x => x*(spectral c e .left x 0 0 - 1)) atTop (𝓝 (-massCoeff c e)) := by
  have hc : Clears (End.left.cuts e) e.h (fun _ => 1) := by
    simpa using! Clears.linear (End.left.cuts e) e.h 0 1
  have ht := (h.clock_limit .left).sub_const 1
  rw [sub_self] at ht
  obtain ⟨a,ha⟩ := partial_limit ((h.rational .left 0 0).sub hc) (h.horizon_zero .left) ht
  rw [massCoeff,neg_neg,ha.limUnder_eq]
  exact ha

/-- The first coefficient of the metric is not a boundary datum. -/
theorem clock_mass (h : Exterior w c e) :
    Tendsto (fun x => x*(w.g (0,e.h-x) 0 0+1)) atTop (𝓝 (massCoeff c e)) := by
  have ht := h.mass_left.neg.add
    ((h.scale_far .left).mul ((h.b_time .left).mul (h.b_time .left)))
  rw [neg_neg,mul_zero,mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [h.far_outer .left] with x hx
  simp only [hx.1,End.view,submatrix_apply,End.time_label,Rod.value,Matrix.add_apply,
    Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,End.height]
  ring

theorem moment (h : Exterior w c e) {i j : Fin 3} {a : ℝ}
    (ht : Tendsto (fun x => x*spectral c e d x i j) atTop (𝓝 a)) :
    Tendsto (fun x => x*spectral c e d (e.h-x) i j) atTop (𝓝 (-a)) :=
  reflected_moment (h.rational d i j) (h.horizon_zero d) ht

end Exterior

/-! ## Mass agreement and spin matching are consequences of the inverse identity -/

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

theorem mass_relation (h : Exterior w c e) {x : ℝ} (hx : x ∉ cuts e) :
    let F := spectral c e .left (e.h-x)
    let G := spectral c e .right x
    F 0 0 * G 0 0 - F 0 1 * G 2 0 + F 0 2 * G 1 0 = 1 := by
  have he := congrArg (fun M : Mat => M 0 0) (Line.opposite h.regular hx .left)
  simp [spectral,End.view,End.labels,End.height,End.other,J,mul_apply,vecMul,dotProduct,Fin.sum_univ_succ] at he ⊢
  linarith

/-- The two mass coefficients agree by the reflected inverse identity. -/
theorem mass (h : Exterior w c e) (d : End) :
    Tendsto (fun x => x*(spectral c e d x 0 0 - 1)) atTop (𝓝 (-massCoeff c e)) := by
  cases d with
  | left => exact h.mass_left
  | right =>
    have hc : Clears (End.left.cuts e) e.h (fun _ => 1) := by
      simpa using! Clears.linear (End.left.cuts e) e.h 0 1
    have hm := reflected_moment ((h.rational .left 0 0).sub hc) (h.horizon_zero .left)
      h.mass_left
    have ha := (h.moment (h.spin_free .left)).mul
      (h.transpose_limit .right (h.axis_zero .right 0))
    have hb := (h.moment (h.transverse_zero .left)).mul
      (h.transpose_limit .right (h.drag_limit .right))
    have he := (((hm.neg.mul (h.clock_limit .right)).add ha).sub hb)
    norm_num at he
    apply he.congr'
    filter_upwards [Clears.avoid (cuts e) _ eventually_ne_atTop] with x hx
    linear_combination -x * h.mass_relation hx

theorem cofactor_spin (h : Exterior w c e) (d : End) {x : ℝ} (hx : x ∉ d.cuts e) :
    let F := spectral c e d x
    let G := spectral c e d.other (e.h-x)
    F 0 2 = -d.sign * (G 0 1 * G 2 2 - G 0 2 * G 2 1) := by
  have hk := mt (d.locate e x).mp hx
  have he := congrArg (fun M : Mat => M 0 d.index)
    (Line.adjugate_pair h.regular hk d.other)
  rw [End.other_other] at he
  cases d <;>
    simp [spectral,End.view,End.labels,End.height,End.index,End.other,End.sign,
      adjugate_fin_three,J,mul_apply,vecMul,dotProduct,Fin.sum_univ_succ] at he ⊢ <;> linarith

def signedSpin (c : Line) (e : Rods) : End → ℝ
  | .left => spin c e .right
  | .right => -spin c e .left

/-- The transverse coefficient is the signed angular momentum from the
other end. No asymptotic twist coefficients have been assumed. -/
theorem spin_axis (h : Exterior w c e) (d : End) :
    Tendsto (fun x => x^2*spectral c e d x 0 2) atTop (𝓝 (signedSpin c e d)) := by
  have hl := (h.moment (h.spin_free d.other)).mul (h.moment (h.axis d.other))
  have ht := h.transpose_limit d.other (h.axis_zero d.other 1)
  obtain ⟨a,ha⟩ := partial_limit (h.rational d.other 2 1) (h.horizon_zero d.other) ht
  have hr := (h.moment (h.transverse_zero d.other)).mul (h.moment ha)
  have he := (hl.sub hr).const_mul (-d.sign)
  rw [neg_zero,zero_mul,sub_zero,neg_mul_neg,mul_one] at he
  rw [show signedSpin c e d = -d.sign * spin c e d.other by
    cases d <;> simp [signedSpin,End.other,End.sign]]
  apply he.congr'
  filter_upwards [Clears.avoid (d.cuts e) _ eventually_ne_atTop] with x hx
  rw [h.cofactor_spin d hx]
  ring

end Exterior

end

end TruthMines.Results.WeylBlackLens
