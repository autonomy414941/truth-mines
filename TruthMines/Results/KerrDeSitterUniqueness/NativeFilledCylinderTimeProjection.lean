/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderIntrinsicEinstein
import Mathlib.Tactic

/-! # Conditional native time-projection metric bound

The actual positive diagonal principal tensor bounds the square of
the genuine time-coordinate differential below when the principal
conformal exponent has a global lower bound. Density of the principal
region and continuity along genuine locally smooth tangent extensions
give the identical inequality on the entire filled cylinder, including
its two filled circles. No actual conformal lower bound, length metric,
or completeness is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local notation "IX" => filledCylinderModel
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Extend a quadratic inequality from a dense set by evaluating the
actual smooth bundle metric along a local extension of a given
native tangent vector. The scalar differential is also native. -/
private theorem quadratic_lower_of_dense {E H M:Type*}
    [NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace H]
    (I:ModelWithCorners ℝ E H)[TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
    (G:PseudoRiemannianMetric I M){S:Set M}(hS:Dense S)
    (f:M→ℝ)(hf:ContMDiff I IR ∞ f)(a:ℝ)
    (h:∀z∈S,∀u:TangentSpace I z,a*(mvfderiv I f z u)^2≤G.form z u u)
    (z:M)(u:TangentSpace I z):
    a*(mvfderiv I f z u)^2≤G.form z u u:=by
  let V:=extend E u
  have hVz:V z=u:=FiberBundle.extend_apply_self E u
  obtain ⟨U,hU,hVs⟩:=exists_contMDiffOn_extend (k:=∞) I E u
  have hV:ContMDiffAt I I.tangent ∞ (fun q=>TotalSpace.mk' E q (V q)) z:=
    (hVs z (mem_of_mem_nhds hU)).contMDiffAt hU
  have hM:ContMDiffAt I IR ∞ (fun q=>G.form q (V q) (V q)) z:=by
    have hpair:ContMDiffAt I (I.prod IR) ∞ (fun q=>TotalSpace.mk' ℝ
        (E:=Bundle.Trivial M ℝ) q (G.form q (V q) (V q))) z:=
      (G.smooth_form z).clm_bundle_apply₂ hV hV
    exact (Bundle.contMDiffAt_section z).mp hpair
  have hT:ContMDiffAt I IR ∞ (fun q=>mvfderiv I f q (V q)) z:=by
    have hmap:ContMDiffAt I.tangent (𝓘(ℝ,ℝ)).tangent ∞ (tangentMap I IR f)
        (TotalSpace.mk' E z (V z)) :=(hf z).contMDiffAt_tangentMap (by simp)
    have hpr:=(contMDiff_snd_tangentBundle_modelSpace (n:=∞) ℝ IR).contMDiffAt
      (x:=tangentMap I IR f (TotalSpace.mk' E z (V z)))
    exact hpr.comp z (hmap.comp z hV)
  let L:M→ℝ:=fun q=>a*(mvfderiv I f q (V q))^2-G.form q (V q) (V q)
  have hL:ContinuousAt L z:=
    (continuousAt_const.mul (hT.continuousAt.pow 2)).sub hM.continuousAt
  have hs:L '' S⊆Iic 0:=by
    rintro _ ⟨q,hq,rfl⟩
    exact sub_nonpos.mpr (h q hq (V q))
  have H:=closure_mono hs (mem_closure_image hL (hS z))
  rw [isClosed_Iic.closure_eq] at H
  change a*(mvfderiv I f z (V z))^2-G.form z (V z) (V z)≤0 at H
  rw [hVz] at H
  exact sub_nonpos.mp H

/-- The genuine time projection of the original product manifold. -/
def cylinderTimeProjection (z:FilledCylinder):ℝ:=z.1

theorem cylinderTimeProjection_smooth:ContMDiff IX IR ∞ cylinderTimeProjection:=
  contMDiff_fst

theorem cylinderTimeProjection_derivative (z:FilledCylinder)(u:TangentSpace IX z):
    mvfderiv IX cylinderTimeProjection z u=u.1:=by
  change mfderiv IX IR (Prod.fst:FilledCylinder→ℝ) z u=_
  rw [mfderiv_fst]
  rfl

theorem cylinderPolarVelocity_time {z:FilledCylinder}(hz:z∈principalCylinderSet)
    (u:TangentSpace IX z):cylinderPolarVelocity false z u 2=u.1:=
  (cylinderCapVelocity_components hz.1 u).1

theorem filledCylinder_principal_time_lower {R m:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (hσ:∀q∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2),m≤F.sigmaField q)
    {z:FilledCylinder}(hz:z∈principalCylinderSet)(u:TangentSpace IX z):
    Real.exp (2*m)*(mvfderiv IX cylinderTimeProjection z u)^2≤G.form z u u:=by
  let q:=cylinderPolarPoint false z
  let w:=cylinderPolarVelocity false z u
  have O:=cylinderCap_overlap hz.1 hz.2
  have hq:q∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2):=
    ⟨mem_univ _,⟨norm_pos_iff.mpr O.1,O.2.1⟩⟩
  have he:Real.exp (2*m)≤Real.exp (2*F.sigmaField q):=Real.exp_le_exp.mpr (by linarith [hσ q hq])
  have hu:w 2=u.1:=cylinderPolarVelocity_time hz u
  rw [hG z hz,cylinderPolarForm_quad,cylinderTimeProjection_derivative]
  change Real.exp (2*m)*u.1^2≤Real.exp (2*F.pField q)*(w 0)^2+
    Real.exp (2*filledA F q)*(w 1)^2+
    Real.exp (2*F.sigmaField q)*((w 2)^2+(w 3)^2)
  rw [←hu]
  calc
    _ ≤ Real.exp (2*F.sigmaField q)*(w 2)^2:=mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_add]
      linarith [mul_nonneg (Real.exp_nonneg (2*F.pField q)) (sq_nonneg (w 0)),
        mul_nonneg (Real.exp_nonneg (2*filledA F q)) (sq_nonneg (w 1)),
        mul_nonneg (Real.exp_nonneg (2*F.sigmaField q)) (sq_nonneg (w 3))]

/-- True native pointwise inequality on the whole filled cylinder,
conditional on the actual global lower bound of the principal
conformal exponent. -/
theorem filledCylinder_time_lower {R m:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (hσ:∀q∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2),m≤F.sigmaField q)
    (z:FilledCylinder)(u:TangentSpace IX z):
    Real.exp (2*m)*(mvfderiv IX cylinderTimeProjection z u)^2≤G.form z u u:=
  quadratic_lower_of_dense IX G principalCylinderSet_dense cylinderTimeProjection
    cylinderTimeProjection_smooth (Real.exp (2*m))
    (fun _ hz u=>filledCylinder_principal_time_lower F G hG hσ hz u) z u

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
