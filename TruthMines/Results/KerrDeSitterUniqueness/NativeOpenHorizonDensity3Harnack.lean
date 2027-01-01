/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonLogAxial3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonDensityHarnack
import Mathlib.Tactic

/-! The actual four-dimensional density estimate restricts isometrically
to the three-dimensional map lift, with identical normalized weight. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def horizonEmbed34 (z:E₃):E₄:=WithLp.toLp 2 ![z 0,z 1,0,z 2]

theorem horizonEmbed34_radialPoint (z:E₃):
    radialPoint4 (horizonEmbed34 z)=radialPoint z:=by
  have H:‖radialProj4 (horizonEmbed34 z)‖^2=‖radialProj z‖^2:=by
    rw [radialNorm4_sq,radialNorm_sq]
    change (z 0)^2+(z 1)^2+0^2=_
    ring
  have h:‖radialProj4 (horizonEmbed34 z)‖=‖radialProj z‖:=by
    nlinarith [norm_nonneg (radialProj4 (horizonEmbed34 z)),norm_nonneg (radialProj z)]
  exact Prod.ext h rfl

theorem horizonEmbed34_isometry:Isometry horizonEmbed34:=by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have H:‖horizonEmbed34 x-horizonEmbed34 y‖^2=‖x-y‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs]
    change (x 0-y 0)^2+(x 1-y 1)^2+((0:ℝ)-0)^2+(x 2-y 2)^2=
      (x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2
    ring
  nlinarith [norm_nonneg (horizonEmbed34 x-horizonEmbed34 y),norm_nonneg (x-y)]

theorem horizonEmbed34_density (S:Space)(right:Bool)(z:E₃):
    horizonDensityLift4 S right (horizonEmbed34 z)=horizonDensityLift3 S right z:=by
  change horizonDensityProfile S right (radialPoint4 (horizonEmbed34 z))=
    horizonDensityProfile S right (radialPoint z)
  rw [horizonEmbed34_radialPoint]

theorem horizonEmbed34_mem (S:Space)(z:E₃):
    horizonEmbed34 z∈horizonDensityDomain4 S ↔ z∈horizonCylinder3 S:=by
  have H:=congrArg Prod.fst (horizonEmbed34_radialPoint z)
  change ‖radialProj4 (horizonEmbed34 z)‖=‖radialProj z‖ at H
  change (‖radialProj4 (horizonEmbed34 z)‖<S.μ*Real.pi ∧
    (horizonEmbed34 z) 3∈Ioo (0:ℝ) Real.pi) ↔
    ‖radialProj z‖<S.μ*Real.pi ∧ z 2∈Ioo (0:ℝ) Real.pi
  rw [H]
  rfl

def nativeOpenHorizonCenter3 (c:ℝ):E₃:=WithLp.toLp 2 ![0,0,c]

theorem horizonEmbed34_center (c:ℝ):
    horizonEmbed34 (nativeOpenHorizonCenter3 c)=nativeOpenHorizonCenter4 c:=by
  ext i
  fin_cases i <;> rfl

/-- Uniform density control in the genuine three-dimensional conductivity
equation. There is no asserted lower bound on the axial logarithm. -/
theorem nativeOpenHorizon_density3_harnack_local {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(right:ℕ→Bool)(c:ℕ→ℝ)
    (hΛS:∀n,(S n).Λ=Λ)(hJT:∀n,(T n).J=J)
    (hLeft:∀n,(S n).horizonAreaLeft≤A)(hRight:∀n,(S n).horizonAreaRight≤A)
    (hc:∀n,c n∈Icc δ (Real.pi-δ)):
    ∃R>0,∀ᶠ n in atTop,
      ball (nativeOpenHorizonCenter3 (c n)) (4*R)⊆horizonCylinder3 (S n) ∧
      ∀x∈closedBall (nativeOpenHorizonCenter3 (c n)) R,
        (1/512:ℝ)≤ horizonDensityLift3 (S n) (right n) x /
          horizonDensityLift3 (S n) (right n) (nativeOpenHorizonCenter3 (c n)) ∧
        horizonDensityLift3 (S n) (right n) x /
          horizonDensityLift3 (S n) (right n) (nativeOpenHorizonCenter3 (c n))≤512:=by
  obtain ⟨R,hR,H⟩:=nativeOpenHorizon_density_harnack_local
    hΛ hJ hδ hδ' S T right c hΛS hJT hLeft hRight hc
  refine ⟨R,hR,?_⟩
  filter_upwards [H] with n hn
  let C:=nativeOpenHorizonCenter3 (c n)
  have hd(x:E₃):dist (horizonEmbed34 x) (nativeOpenHorizonCenter4 (c n))=dist x C:=by
    rw [←horizonEmbed34_center]
    exact horizonEmbed34_isometry.dist_eq _ _
  have hdom:ball C (4*R)⊆horizonCylinder3 (S n):=by
    intro x hx
    apply (horizonEmbed34_mem (S n) x).mp
    apply hn.1
    rw [mem_ball,hd]
    exact hx
  refine ⟨hdom,?_⟩
  have hp:0<horizonDensityLift3 (S n) (right n) C:=
    horizonDensityLift3_pos (S n) (right n) (hdom (mem_ball_self (by positivity)))
  intro x hx
  have hx4:horizonEmbed34 x∈closedBall (nativeOpenHorizonCenter4 (c n)) R:=by
    rw [mem_closedBall,hd]
    exact hx
  have h:=hn.2 _ hx4
  rw [←horizonEmbed34_center,horizonEmbed34_density,horizonEmbed34_density] at h
  refine ⟨(le_div_iff₀ hp).2 ?_,(div_le_iff₀ hp).2 h.2⟩
  change 1/512*horizonDensityLift3 (S n) (right n) C≤_
  linarith [h.1]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
