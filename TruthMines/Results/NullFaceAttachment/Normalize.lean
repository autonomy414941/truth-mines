module

public import TruthMines.Results.NullFaceAttachment.LightCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Normalizing the target inequalities using only continuity at the exit -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

namespace Atlas

open Chart
attribute [local instance] Chart.formSpace Chart.formGroup

variable {b : Sym2Field4} {A : Set Vec4}

lemma target_at_scale {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (h : ∀ y ∈ closedBall (0:Event) 1, ∀ i j, ContinuousAt (fun z => b z i j) (scaled r hr y))
    (hs : ∀ y i j, b y i j = b y j i)
    (he : ∀ y ∈ closedBall (0:Event) 1, ‖matrixForm pack (b (scaled r hr y)) -
      matrixForm pack minkowskiMat4‖ ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ Target (components (scaled r hr) b) C := by
  let C := 4/r^2
  have hi : C*r^2 = 4 := div_mul_cancel₀ _ (by positivity)
  have hc : 4 ≤ C := by
    apply (le_div_iff₀ (by positivity : 0 < r^2)).mpr
    nlinarith
  have hc' : 16 ≤ C ^ 2 := by nlinarith
  refine ⟨C,by linarith,?_,fun _ => matrix_symmetric _ (hs _),?_,?_⟩
  · intro y hy
    exact ((tensor_cont _ (h _ (ball_subset_closedBall hy))).comp
      (scaled r hr).continuous.continuousAt).continuousWithinAt
  · intro y hy V
    rw [components,matrix_scale,← mul_assoc,hi]
    linarith only [(cone_pair (he y (ball_subset_closedBall hy)) V).1,
      mul_le_mul_of_nonneg_right hc' (sq_nonneg V.1),sq_nonneg ‖V‖,sq_nonneg V.1]
  · intro y hy V
    rw [components,matrix_scale,← mul_assoc,hi]
    linarith only [(cone_pair (he y (ball_subset_closedBall hy)) V).2,
      mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖V.2‖),sq_nonneg V.1]

lemma shrink (hA : IsOpen A) (hz : (0:Vec4) ∈ A)
    (hc : ∀ y ∈ A, ∀ i j, ContinuousAt (fun q => b q i j) y)
    (h0 : b 0 = minkowskiMat4) (hs : ∀ y i j, b y i j = b y j i) :
    ∃ (r : ℝ) (hr : 0 < r), MapsTo (scaled r hr) (closedBall (0:Event) 1) A ∧
      ∃ C, 1 ≤ C ∧ Target (components (scaled r hr) b) C := by
  have h := tensor_cont pack (hc _ hz)
  have he : ∀ᶠ z in 𝓝 (0:Vec4),
      ‖matrixForm pack (b z) - matrixForm pack minkowskiMat4‖ < 1/2 := by
    apply (h.sub continuousAt_const).norm.tendsto.eventually_lt_const
    simp [h0]
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp ((hA.eventually_mem hz).and he)
  let K := ‖pack.toContinuousLinearMap‖
  have hK : 0 ≤ K := norm_nonneg _
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min zero_lt_one
    (show 0 < δ/(K+1) by positivity))
  obtain ⟨hr1,hrδ⟩ := lt_min_iff.mp hr'
  have hk (y : Event) (hy : y ∈ closedBall (0:Event) 1) :
      scaled r hr y ∈ ball (0:Vec4) δ := by
    have hn : ‖pack y‖ ≤ K :=
      (pack.toContinuousLinearMap.le_opNorm y).trans
        (mul_le_of_le_one_right hK (mem_closedBall_zero_iff.mp hy))
    rw [mem_ball_zero_iff,scaled_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    apply (mul_le_mul_of_nonneg_left hn hr.le).trans_lt
    linarith only [(lt_div_iff₀ (show 0 < K+1 by positivity)).mp hrδ,hr]
  have hh' : MapsTo (scaled r hr) (closedBall (0:Event) 1) A :=
    fun y hy => (hh (hk y hy)).1
  exact ⟨r,hr,hh',target_at_scale hr hr1.le (fun _ hy => hc _ (hh' hy)) hs
    (fun _ hy => (hh (hk _ hy)).2.le)⟩

end Atlas

end TruthMines.Results.NullFaceAttachment
