module

public import TruthMines.Results.VacuumCurvatureContinuation.SmallRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An inward velocity for every intermediate point of a ray -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

variable {g : Tensor} {E : Tetrad} {R Λ M r t b s : ℝ} {v : Space} {f : Family g E}

def Family.arc (f : Family g E) (s b : ℝ) (v : Space) (t : ℝ) :=
  f.pos (s,launch g E b v t)

def Family.velocity (f : Family g E) (s b : ℝ) (v : Space) (t : ℝ) :=
  diff (label (direction (tangent g E t) v)) f.pos (s,launch g E b v t)

theorem Family.arc_rate (f : Family g E) (c : Control g E R Λ M)
    (ht : t ∈ Ioo (-R) 0) (htb : t ≤ b) (hb : b ≤ 0) (s : ℝ) (v : Space) :
    HasDerivAt (f.arc s b v) (f.velocity s b v t) t :=
  (f.pos_diff (s,launch g E b v t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (launch_rate c ht htb hb v))

theorem velocity_near (a : Small R Λ M r) (c : Control g E R Λ M)
    (ht : -r ≤ t) (htb : t ≤ b) (hb : b < 0) (hv : ‖v‖ ≤ 1+r) (hs : s ∈ Icc (0:ℝ) 1)
    (h : Holds f R (launch g E b v t)) {w : Space} (hw : ‖v-w‖ ≤ r) :
    ‖f.velocity s b v t - realize E (f.arc s b v t) (straight (tangent g E t) w s)‖ ≤ gap Λ / 4 := by
  let u := launch g E b v t
  let z := tangent g E t
  let i := direction z v
  have hp := h.inCone s hs
  have hh := a.span ht htb hb
  have ht' : t ∈ Time.span R := ⟨hh.1.le,hh.2⟩
  have hu := a.bound c ht htb hb hv
  have he := (h.first c (a.shoots c hu) hs i).2
  have hd := dir_le c ht' (a.le_two hv)
  have hm := c.positive
  have hq := c.bend_pos
  have hk : 0 ≤ costX M := by unfold costX; positivity
  have he' : ‖f.X (label i) (s,u) - flat (straight z v s)‖ ≤ costX M*(6*M*r)*(1+6*M) := by
    rw [show z = tangent g E t from rfl,flat_straight _ _ hh.2,add_comm,← sub_sub]
    rw [launch_origin] at he
    exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hk) hd
      (norm_nonneg _) (by have := a.pos; positivity))
  have hnear : ‖flat (straight z v s) - flat (straight z w s)‖ ≤ 2*M*r := by
    rw [← map_sub]
    exact (flat_le _).trans ((straight_near hw hs).trans
      (mul_le_mul_of_nonneg_right (tangent_bound c ⟨ht'.1,ht'.2.le⟩) a.pos.le))
  have hf := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he' hnear)
  have hg := (op_le (c.lift _ hp) hf).trans a.side.le
  rw [map_sub,Family.X,push_co c.data hp] at hg
  exact hg

theorem velocity_inward (a : Small R Λ M r) (c : Control g E R Λ M) (l : Facing g E R Λ)
    (ht : -r ≤ t) (htb : t ≤ b) (hb : b < 0) (hv : ‖v‖ ≤ 1+r) (hs : s ∈ Icc (0:ℝ) 1)
    (h : Holds f R (launch g E b v t)) :
    inward (f.arc s b v t) (f.velocity s b v t) := by
  obtain ⟨w,hw,hvw⟩ := shrink_direction a.pos hv
  have hh := a.span ht htb hb
  have he : tangent g E t = localize g E (center t) timeUnit := ite_eq_left hh.2
  have hl := l.vertical c.data (center_mem ⟨hh.1.le,hh.2⟩) (by simp [center_eq])
  rw [← he] at hl
  exact l.inward c.data (h.inCone s hs) (straight_forward hl.1 hw hs)
    (by rw [straight_time]; exact hl.2) (velocity_near a c ht htb hb hv hs h hvw)

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
