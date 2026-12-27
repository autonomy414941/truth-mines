module

public import TruthMines.Results.VacuumCurvatureContinuation.Straight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One radius for all truncation times -/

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

/-- Use the same positive parameter for the time depth and for the
first enlargement of the comparison cone. It can be reduced further. -/
structure Small (R Λ M r : ℝ) : Prop where
  pos : 0 < r
  lt : r < R
  one : r < 1
  size_lt : 6*M*r < 1
  stay : r + 2*M*(6*M*r) < R
  frame : 4*M^2*(6*M*r) < 1
  jacobi : 4*(bend M * (6*M*r)) < 1
  side : M*(costX M*(6*M*r)*(1+6*M) + 2*M*r) < gap Λ / 4

variable {g : Tensor} {E : Tetrad} {R Λ M r t b : ℝ} {v : Space}

theorem tiny {f : ℝ → ℝ} {a : ℝ} (h : Continuous f) (ha : f 0 < a) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x < a :=
  h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds ha)

theorem small (c : Control g E R Λ M) : ∃ r, Small R Λ M r := by
  have hr := c.data.pos
  have hh := gap_pos c.data.positive
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), Small R Λ M r := by
    filter_upwards [self_mem_nhdsWithin,
      tiny (f := id) continuous_id hr,tiny (f := id) continuous_id zero_lt_one,
      tiny (f := fun r => 6*M*r) (a := 1) (by fun_prop) (by simp),
      tiny (f := fun r => r + 2*M*(6*M*r)) (a := R) (by fun_prop) (by simpa using hr),
      tiny (f := fun r => 4*M^2*(6*M*r)) (a := 1) (by fun_prop) (by simp),
      tiny (f := fun r => 4*(bend M*(6*M*r))) (a := 1) (by fun_prop) (by simp),
      tiny (f := fun r => M*(costX M*(6*M*r)*(1+6*M)+2*M*r))
        (a := gap Λ / 4) (by fun_prop) (by simp; positivity)]
      with x h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  exact ev.exists

theorem Small.span (a : Small R Λ M r) (ht : -r ≤ t) (htb : t ≤ b) (hb : b < 0) :
    t ∈ Ioo (-R) 0 := ⟨(neg_lt_neg a.lt).trans_le ht,htb.trans_lt hb⟩

theorem Small.le_two (a : Small R Λ M r) (hv : ‖v‖ ≤ 1+r) : ‖v‖ ≤ 2 := by
  linarith [a.one]

theorem Small.bound (a : Small R Λ M r) (c : Control g E R Λ M)
    (ht : -r ≤ t) (htb : t ≤ b) (hb : b < 0) (hv : ‖v‖ ≤ 1+r) :
    ‖shot (launch g E b v t)‖ ≤ 6*M*r :=
  (launch_le c (a.span ht htb hb).1.le htb hb.le (a.le_two hv)).trans
    (mul_le_mul_of_nonneg_left (neg_le.mp ht) (mul_nonneg (by norm_num) c.positive.le))

theorem Small.shoots (a : Small R Λ M r) (c : Control g E R Λ M) {u : V}
    (hu : ‖shot u‖ ≤ 6*M*r) : short M u :=
  ⟨hu.trans a.size_lt.le,(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu c.bend_pos.le)
    (by norm_num)).trans a.jacobi.le⟩

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
