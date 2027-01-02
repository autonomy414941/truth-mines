/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRadialThinTwist
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserFiniteBallChain3
import Mathlib.Tactic

/-! # Actual overlapping radial charts for finite Harnack chains

Both inward normal charts contain a line of centers from the
collapsed circle to the angular midpoint. Folding the radial
coordinate on the common midpoint ball is distance decreasing,
and transfers the actual twist square without changing its value.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerRadialMeridian (d s:ℝ):E₃:=WithLp.toLp 2 ![d,0,s]

theorem cornerRadialMeridian_coords (d s:ℝ):
    cornerRadialMeridian d s 0=d ∧ cornerRadialMeridian d s 1=0 ∧
      cornerRadialMeridian d s 2=s:=⟨rfl,rfl,rfl⟩

theorem cornerRadialMeridian_radialNorm (d s:ℝ):
    ‖radialProj (cornerRadialMeridian d s)‖=|d|:=by
  have H:=radialNorm_sq (cornerRadialMeridian d s)
  change ‖radialProj (cornerRadialMeridian d s)‖^2=d^2+0^2 at H
  nlinarith [norm_nonneg (radialProj (cornerRadialMeridian d s)),abs_nonneg d,sq_abs d]

theorem cornerRadialMeridian_dist_sq (a b c d:ℝ):
    dist (cornerRadialMeridian a b) (cornerRadialMeridian c d)^2=
      (a-c)^2+(b-d)^2:=by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  change ‖a-c‖^2+‖(0:ℝ)-0‖^2+‖b-d‖^2=_
  simp [Real.norm_eq_abs,sq_abs]

theorem cornerRadialCenter_dist (a b:ℝ):
    dist (cornerRadialMeridian a 0) (cornerRadialMeridian b 0)=|a-b|:=by
  have H:=cornerRadialMeridian_dist_sq a 0 b 0
  nlinarith [abs_nonneg (a-b),sq_abs (a-b),dist_nonneg (x:=cornerRadialMeridian a 0) (y:=cornerRadialMeridian b 0)]

theorem radialProj_norm_le (z:E₃):‖radialProj z‖≤‖z‖:=by
  have H:=radialSplit3_norm_sq z
  nlinarith [norm_nonneg z,norm_nonneg (radialProj z),sq_nonneg (z 2)]

theorem radialNorm_center_dist_le {d:ℝ}(hd:0≤d)(z:E₃):
    |‖radialProj z‖-d|≤‖radialProj (z-cornerRadialMeridian d 0)‖:=by
  have he:‖radialProj (cornerRadialMeridian d 0)‖=d:=(cornerRadialMeridian_radialNorm d 0).trans (abs_of_nonneg hd)
  calc
    _=|‖radialProj z‖-‖radialProj (cornerRadialMeridian d 0)‖|:=by rw [he]
    _≤‖radialProj z-radialProj (cornerRadialMeridian d 0)‖:=abs_norm_sub_norm_le _ _
    _=_:=by rw [map_sub]

/-- Fixed-size balls along either half of the angular meridian lie
strictly inside its true signed radial chart. -/
theorem cornerRadialCenter_ball_subset {d:ℝ}(hd:0≤d)(hd':d≤Real.pi/4):
    ball (cornerRadialMeridian d 0) (4*(1/16:ℝ))⊆cornerEdgeRadialDomain3:=by
  intro z hz
  have hdist:‖z-cornerRadialMeridian d 0‖<1/4:=by
    rw [mem_ball,dist_eq_norm] at hz
    linarith
  have hR:|‖radialProj z‖-d|<1/4:=(radialNorm_center_dist_le hd z).trans_lt
    ((radialProj_norm_le _).trans_lt hdist)
  have H:=radialSplit3_norm_sq (z-cornerRadialMeridian d 0)
  change ‖z-cornerRadialMeridian d 0‖^2=
    ‖radialProj (z-cornerRadialMeridian d 0)‖^2+(z 2-0)^2 at H
  have ht:|z 2|≤‖z-cornerRadialMeridian d 0‖:=by
    nlinarith [abs_nonneg (z 2),sq_abs (z 2),norm_nonneg (z-cornerRadialMeridian d 0),
      sq_nonneg ‖radialProj (z-cornerRadialMeridian d 0)‖]
  change (‖radialProj z‖∈Ioo (-(Real.pi/3)) (Real.pi/3)) ∧ z 2∈Ioo (-1/2:ℝ) (1/2)
  exact ⟨⟨by linarith [norm_nonneg (radialProj z),Real.pi_pos],
    by linarith [(abs_lt.mp hR).2,Real.pi_gt_three]⟩,
    ⟨by linarith [(abs_lt.mp (ht.trans_lt hdist)).1],
     by linarith [(abs_lt.mp (ht.trans_lt hdist)).2]⟩⟩

def cornerRadialChainCenter (d₀ d₁:ℝ)(j:ℕ):E₃:=
  cornerRadialMeridian (d₀+(j:ℝ)/16*(d₁-d₀)) 0

theorem cornerRadialChainCenter_ends (d₀ d₁:ℝ):
    cornerRadialChainCenter d₀ d₁ 0=cornerRadialMeridian d₀ 0 ∧
    cornerRadialChainCenter d₀ d₁ 16=cornerRadialMeridian d₁ 0:=by
  constructor <;> simp [cornerRadialChainCenter]

theorem cornerRadialChainCenter_step {d₀ d₁:ℝ}(h₀:d₀∈Icc 0 (Real.pi/4))
    (h₁:d₁∈Icc 0 (Real.pi/4))(j:ℕ):
    dist (cornerRadialChainCenter d₀ d₁ j) (cornerRadialChainCenter d₀ d₁ (j+1))≤1/16:=by
  unfold cornerRadialChainCenter
  rw [cornerRadialCenter_dist]
  have E:d₀+(j:ℝ)/16*(d₁-d₀)-(d₀+((j+1:ℕ):ℝ)/16*(d₁-d₀))=(d₀-d₁)/16:=by push_cast;ring
  rw [E,abs_div,abs_of_pos (by norm_num:0<(16:ℝ))]
  apply (div_le_div_iff_of_pos_right (by norm_num:0<(16:ℝ))).mpr
  exact abs_le.mpr ⟨by linarith [h₀.1,h₁.2,Real.pi_lt_four],
    by linarith [h₀.2,h₁.1,Real.pi_lt_four]⟩

theorem cornerRadialChainCenter_ball_subset {d₀ d₁:ℝ}(h₀:d₀∈Icc 0 (Real.pi/4))
    (h₁:d₁∈Icc 0 (Real.pi/4)){j:ℕ}(hj:j≤16):
    ball (cornerRadialChainCenter d₀ d₁ j) (4*(1/16:ℝ))⊆cornerEdgeRadialDomain3:=by
  have hJ:0≤(j:ℝ)/16∧(j:ℝ)/16≤1:=by
    constructor
    · positivity
    · have H:(j:ℝ)≤16:=by exact_mod_cast hj
      linarith
  apply cornerRadialCenter_ball_subset
  · have H0:=mul_nonneg (sub_nonneg.mpr hJ.2) h₀.1
    have H1:=mul_nonneg hJ.1 h₁.1
    nlinarith
  · have H0:=mul_le_mul_of_nonneg_left h₀.2 (sub_nonneg.mpr hJ.2)
    have H1:=mul_le_mul_of_nonneg_left h₁.2 hJ.1
    nlinarith

/-- The true change from one inward normal distance to the other. -/
def cornerRadialSwitch (z:E₃):E₃:=
  cornerRadialMeridian (Real.pi/2-‖radialProj z‖) (z 2)

theorem cornerRadialSwitch_midpoint_dist_le (z:E₃):
    dist (cornerRadialSwitch z) (cornerRadialMeridian (Real.pi/4) 0)≤
      dist z (cornerRadialMeridian (Real.pi/4) 0):=by
  let d:ℝ:=Real.pi/4
  have hD:=radialNorm_center_dist_le (show 0≤d by dsimp [d];positivity) z
  have hSq:=pow_le_pow_left₀ (abs_nonneg _) hD 2
  rw [sq_abs] at hSq
  have H:=radialSplit3_norm_sq (z-cornerRadialMeridian d 0)
  change ‖z-cornerRadialMeridian d 0‖^2=
    ‖radialProj (z-cornerRadialMeridian d 0)‖^2+(z 2-0)^2 at H
  have H':dist (cornerRadialSwitch z) (cornerRadialMeridian d 0)^2=
      (Real.pi/2-‖radialProj z‖-d)^2+(z 2-0)^2:=cornerRadialMeridian_dist_sq _ _ _ _
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [show dist z (cornerRadialMeridian (Real.pi/4) 0)=‖z-cornerRadialMeridian (Real.pi/4) 0‖ from dist_eq_norm _ _]
  dsimp [d] at *
  nlinarith

theorem cornerRadialSwitch_twist_eq (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 t:ℝ)(z:E₃)(hz:‖radialProj z‖≤Real.pi/2):
    cornerEdgeTwistSquare3 S T left north false r0 t (cornerRadialSwitch z)=
      cornerEdgeTwistSquare3 S T left north true r0 t z:=by
  rw [cornerEdgeTwistSquare3_apply,cornerEdgeTwistSquare3_apply]
  rw [show cornerRadialSwitch z 2=z 2 from rfl]
  rw [show ‖radialProj (cornerRadialSwitch z)‖=Real.pi/2-‖radialProj z‖ from
    (cornerRadialMeridian_radialNorm _ _).trans (abs_of_nonneg (sub_nonneg.mpr hz))]
  simp [cornerNormalOffset,cornerNormalSign,sub_eq_add_neg]

/-- A shorter true radial cylinder is inside the center ball. -/
theorem cornerRadialThinCylinder_subset {ε:ℝ}(hε:ε≤(1/16:ℝ)/2):
    radialThinCylinder ε (-(1/16:ℝ)/2) ((1/16:ℝ)/2)⊆ball (0:E₃) (1/16:ℝ):=by
  rw [radialThinCylinder_eq]
  intro z hz
  change radialProj z∈ball (0:E₂) ε ∧ z 2∈Icc (-(1/16:ℝ)/2) ((1/16:ℝ)/2) at hz
  rw [mem_ball,dist_zero_right] at hz
  have hR:‖radialProj z‖<1/32:=by linarith [hz.1]
  have ht:|z 2|≤1/32:=abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  rw [mem_ball,dist_zero_right]
  have H:=radialSplit3_norm_sq z
  nlinarith [sq_abs (z 2),abs_nonneg (z 2),norm_nonneg z,norm_nonneg (radialProj z),
    pow_le_pow_left₀ (abs_nonneg (z 2)) ht 2,
    pow_le_pow_left₀ (norm_nonneg (radialProj z)) hR.le 2]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
