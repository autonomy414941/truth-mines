module

public import TruthMines.Results.VacuumLens.CornerCofactor
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular values and angular derivatives in the original Weyl coordinate
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology Test

theorem punctured_value {f : ℝ → ℝ} {x y : ℝ} (hd : DifferentiableAt ℝ f x)
    (hl : Tendsto f (𝓝[≠] x) (𝓝 y)) : f x = y :=
  tendsto_nhds_unique (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hl

theorem left_slope {f : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ f x)
    (hz : f x = 0) :
    Tendsto (fun X => f X/(x-X)) (𝓝[≠] x) (𝓝 (-deriv f x)) := by
  refine (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).neg.congr' ?_
  exact Eventually.of_forall fun X => by
    dsimp only
    rw [slope_def_field,hz,sub_zero,show x-X = -(X-x) by ring,div_neg]

namespace Exterior

variable {e : Exterior} {j k : ℝ}

theorem Source.time_row (p : e.Source j k) (ht : e.h < e.A.tip) (Q : Test) :
    DifferentiableAt ℝ (e.A.form e.h e.B e.A.rowT Q) e.A.tip :=
  Chain.regular_row (p.ends.left.time_row ht)
    (p.right.separated p.length ht) (corner_away p.length ht)

theorem Source.angle_row (p : e.Source j k) (ht : e.h < e.A.tip) (Q : Test) :
    DifferentiableAt ℝ (e.A.form e.h e.B e.A.rowF Q) e.A.tip :=
  Chain.regular_row (p.ends.left.angle_row ht)
    (p.right.separated p.length ht) (corner_away p.length ht)

theorem Source.ta (p : e.Source j k) (ht : e.h < e.A.tip) :
    Tendsto e.ta (𝓝[≠] e.A.tip) (𝓝 (e.ta e.A.tip)) :=
  (p.time_row ht axis).continuousAt.continuousWithinAt

theorem Source.fa (p : e.Source j k) (ht : e.h < e.A.tip) :
    Tendsto e.fa (𝓝[≠] e.A.tip) (𝓝 (e.fa e.A.tip)) :=
  (p.angle_row ht axis).continuousAt.continuousWithinAt

theorem Source.aa (p : e.Source j k) (ht : e.h < e.A.tip) :
    Tendsto (fun X => (e.A.tip-X)*e.aa X) (𝓝[≠] e.A.tip) (𝓝 (-(1/(e.A.α*e.A.r)))) := by
  refine (p.left.period ht).neg.congr' ?_
  exact Eventually.of_forall fun X => by unfold Exterior.aa; ring

theorem Source.tf_slope (p : e.Source j k) (ht : e.h < e.A.tip) :
    Tendsto (fun X => e.tf X/(e.A.tip-X)) (𝓝[≠] e.A.tip)
      (𝓝 (-deriv e.tf e.A.tip)) :=
  left_slope (p.time_row ht _) (punctured_value (p.time_row ht _) (p.left.mixed ht))

theorem Source.ff_slope (p : e.Source j k) (ht : e.h < e.A.tip) :
    Tendsto (fun X => e.ff X/(e.A.tip-X)) (𝓝[≠] e.A.tip)
      (𝓝 (-deriv e.ff e.A.tip)) :=
  left_slope (p.angle_row ht _) (punctured_value (p.angle_row ht _) (p.left.angle ht))

theorem Source.primitive (p : e.Source j k) (ht : e.h < e.A.tip) (hb : e.Balance) :
    -deriv e.ff e.A.tip + 2*e.n*e.fa e.A.tip + (e.n:ℝ)^2*(-(1/(e.A.α*e.A.r))) = e.A.α/e.A.r := by
  have hl := ((p.ff_slope ht).add ((p.fa ht).const_mul (2*(e.n:ℝ)))).add
    ((p.aa ht).const_mul ((e.n:ℝ)^2))
  refine tendsto_nhds_unique (hl.congr' ?_) hb.first
  filter_upwards [self_mem_nhdsWithin] with X hX
  have hx := sub_ne_zero.mpr (show e.A.tip ≠ X from Ne.symm hX)
  rw [neighbour_expansion]
  field_simp

theorem Source.determinant (p : e.Source j k) (ht : e.h < e.A.tip) :
    -e.angularJet.det = (1/e.A.r)^2 := by
  have h₁ := ((p.ff_slope ht).mul (p.aa ht)).sub ((p.fa ht).pow 2)
  have h₂ := ((p.tf_slope ht).mul (p.aa ht)).sub ((p.fa ht).mul (p.ta ht))
  have h₃ := ((p.left.mixed ht).mul (p.fa ht)).sub ((p.left.angle ht).mul (p.ta ht))
  have hl := (((p.left.time ht).mul h₁).sub ((p.left.mixed ht).mul h₂)).add
    ((p.ta ht).mul h₃)
  have he := tendsto_nhds_unique (hl.congr' (f₂ := fun _ => (-1:ℝ)) (by
    filter_upwards [self_mem_nhdsWithin,p.near_left e.A.tip] with X hX hp
    have hx := sub_ne_zero.mpr (show e.A.tip ≠ X from Ne.symm hX)
    refine Eq.trans ?_ hp.shear
    unfold tt tf ff
    field_simp)) tendsto_const_nhds
  simp only [zero_mul,sub_zero,mul_zero,add_zero] at he
  have hr : 0 < e.A.r := p.left.positive _ (mem_erase.mpr ⟨ht.ne',p.left.tip_mem⟩)
  have ha := e.A.α_pos
  simp [angularJet,Matrix.det_fin_two]
  unfold Exterior.ff Exterior.fa at he
  field_simp at he ⊢
  linarith only [he]

open TruthMines.Core.Geometry.Lorentzian.Ernst

/-- The reciprocal ratios of angle fractions and the determinant force the entire angular jet. -/
theorem Source.jet (p : e.Source j k) (ht : e.h < e.A.tip) (hb : e.Balance) :
    -deriv e.ff e.A.tip = (e.A.α^2-(e.n:ℝ)^2)/(e.A.α*e.A.r) ∧
      e.fa e.A.tip = e.n/(e.A.α*e.A.r) := by
  have hr : 0 < e.A.r := p.left.positive _ (mem_erase.mpr ⟨ht.ne',p.left.tip_mem⟩)
  have hd := p.determinant ht
  have hv := neg_det_scaled_killing_gram 1 1 (-deriv e.ff e.A.tip) (e.fa e.A.tip) (-(1/(e.A.α*e.A.r)))
  simp only [one_pow,one_mul] at hv
  change -e.angularJet.det = _ at hv
  rw [hv] at hd
  have hp := p.primitive ht hb
  have ha := e.A.α_pos
  field_simp at hd hp
  have hm : e.A.α*e.A.r*e.fa e.A.tip-e.n=0 := by
    apply sq_eq_zero_iff.mp
    linarith only [congrArg (e.A.α * ·) hd,hp]
  constructor
  · field_simp
    linarith only [hp,congrArg (fun x : ℝ => e.n*x) hm]
  · field_simp
    linarith only [hm]

end Exterior

end TruthMines.Results.VacuumLens
