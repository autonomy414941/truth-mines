/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticSchouten
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The undivided static Cotton identity

Differentiate the native static Hessian equation using compatibility,
commute the genuine connection using torsion-freeness, and substitute the
proved three-dimensional Schouten reconstruction. No division by the lapse
is taken, so the identity remains valid on either horizon. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

/-- The native lapse differential is the metric pairing with its true gradient. -/
theorem staticGrad_pair (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (u : TangentSpace I3 p) :
    S.g.form p (riemannianGrad S.g S.V p) u = mvfderiv I3 S.V p u := by
  exact congrArg (fun L : Module.Dual ℝ (TangentSpace I3 p) => L u)
    ((S.g.musical p).apply_symm_apply (mfderiv I3 𝓘(ℝ, ℝ) S.V p).toLinearMap)

/-- Covariant differentiation of the actual Ricci form evaluated on native
smooth germs, with the two argument derivatives subtracted. -/
def staticRicciRate (S : CompactOrientedStaticDeSitterTriple M) (X Y Z : Fld) (p : M) : ℝ :=
  mvfderiv I3 (fun q => S.ricci q (Y q) (Z q)) p (X p) -
    S.ricci p (S.cov Y p (X p)) (Z p) -
    S.ricci p (Y p) (S.cov Z p (X p))

/-- The signed trace-free spatial Ricci form used in the divergence identity:
its greatest eigenvalue corresponds to the least Ricci eigenvalue. -/
def staticWeyl3 (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ :=
  (2 * S.Λ / 3) • S.g.form p - S.ricci p

theorem staticWeyl3_eq_neg_tracelessRicci (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    staticWeyl3 S p = -S.tracelessRicci p := by
  ext u v
  change (2 * S.Λ / 3) * S.g.form p u v - S.ricci p u v =
    -(S.ricci p u v - (2 * S.Λ / 3) * S.g.form p u v)
  ring

def staticWeylRate (S : CompactOrientedStaticDeSitterTriple M) (X Y Z : Fld) (p : M) : ℝ :=
  mvfderiv I3 (fun q => staticWeyl3 S q (Y q) (Z q)) p (X p) -
    staticWeyl3 S p (S.cov Y p (X p)) (Z p) -
    staticWeyl3 S p (Y p) (S.cov Z p (X p))

theorem staticWeylRate_eq_neg_RicciRate (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) (X Y Z : Fld)
    (hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) U)
    (hZ : ContMDiffOn I3 I3.tangent ∞ (T% Z) U) :
    staticWeylRate S X Y Z p = -staticRicciRate S X Y Z p := by
  let G := S.g.pairField Y Z
  let E := fun q => S.ricci q (Y q) (Z q)
  let c := 2 * S.Λ / 3
  have dy := ((hY p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have dz := ((hZ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have dg : MDifferentiableAt I3 𝓘(ℝ, ℝ) G p :=
    S.g.pairField_mdifferentiableAt _ _ p dy dz
  have de : MDifferentiableAt I3 𝓘(ℝ, ℝ) E p :=
    (((staticRicci_eval_smoothOn S hU Y Z hY hZ p hp).contMDiffAt
      (hU.mem_nhds hp))).mdifferentiableAt (by simp)
  have dc : MDifferentiableAt I3 𝓘(ℝ, ℝ) (fun _ : M => c) p := mdifferentiableAt_const
  have heq : (fun q => staticWeyl3 S q (Y q) (Z q)) = (fun _ : M => c) * G - E := by
    funext q
    rfl
  have H := S.cov_compatible p Y Z dy dz (X p)
  change mvfderiv I3 G p (X p) =
    S.g.form p (S.cov Y p (X p)) (Z p) + S.g.form p (S.cov Z p (X p)) (Y p) at H
  rw [S.g.symmetric p (S.cov Z p (X p)) (Y p)] at H
  unfold staticWeylRate staticRicciRate
  rw [heq, mvfderiv_sub (dc.mul dg) de, mvfderiv_mul dc dg, mvfderiv_const]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero, add_zero,
    staticWeyl3]
  change c * mvfderiv I3 G p (X p) - mvfderiv I3 E p (X p) -
    (c * S.g.form p (S.cov Y p (X p)) (Z p) - S.ricci p (S.cov Y p (X p)) (Z p)) -
    (c * S.g.form p (Y p) (S.cov Z p (X p)) - S.ricci p (Y p) (S.cov Z p (X p))) = _
  rw [H]
  ring

private theorem staticHessian_derivative (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) (X Y Z : Fld)
    (hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) U)
    (hZ : ContMDiffOn I3 I3.tangent ∞ (T% Z) U) :
    S.g.form p (S.cov (along S.cov Y (riemannianGrad S.g S.V)) p (X p)) (Z p) -
      S.g.form p (S.cov (riemannianGrad S.g S.V) p (S.cov Y p (X p))) (Z p) =
      S.V p * staticRicciRate S X Y Z p +
        mvfderiv I3 S.V p (X p) * (S.ricci p (Y p) (Z p) - S.Λ * S.g.form p (Y p) (Z p)) := by
  let Grad := riemannianGrad S.g S.V
  let A := along S.cov Y Grad
  let G := S.g.pairField Y Z
  let E := fun q => S.ricci q (Y q) (Z q)
  have dy := ((hY p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have dz := ((hZ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have da : MDifferentiableAt I3 I3.tangent (T% A) p :=
    (((CurvatureHessian.along_contMDiffOn S.cov S.cov_smooth hU Y Grad hY
      S.gradV_smooth.contMDiffOn p hp).contMDiffAt (hU.mem_nhds hp))).mdifferentiableAt (by simp)
  have dg : MDifferentiableAt I3 𝓘(ℝ, ℝ) G p :=
    S.g.pairField_mdifferentiableAt _ _ p dy dz
  have de : MDifferentiableAt I3 𝓘(ℝ, ℝ) E p :=
    (((staticRicci_eval_smoothOn S hU Y Z hY hZ p hp).contMDiffAt
      (hU.mem_nhds hp))).mdifferentiableAt (by simp)
  have dv : MDifferentiableAt I3 𝓘(ℝ, ℝ) S.V p :=
    (S.V_smooth p).mdifferentiableAt (by simp)
  have dc : MDifferentiableAt I3 𝓘(ℝ, ℝ) (fun _ : M => S.Λ) p := mdifferentiableAt_const
  have hPair : S.g.pairField A Z = S.V * (E - (fun _ : M => S.Λ) * G) := by
    funext q
    change S.g.form q (S.cov Grad q (Y q)) (Z q) =
      S.V q * (S.ricci q (Y q) (Z q) - S.Λ * S.g.form q (Y q) (Z q))
    have h := S.static_ricci q (Y q) (Z q)
    change S.V q * S.ricci q (Y q) (Z q) = _ at h
    linear_combination -h
  have hd := S.cov_compatible p A Z da dz (X p)
  change mvfderiv I3 (S.g.pairField A Z) p (X p) =
    S.g.form p (S.cov A p (X p)) (Z p) + S.g.form p (S.cov Z p (X p)) (A p) at hd
  rw [hPair, mvfderiv_mul dv (de.sub (dc.mul dg)),
    mvfderiv_sub de (dc.mul dg), mvfderiv_mul dc dg, mvfderiv_const] at hd
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero,
    add_zero] at hd
  have hg := S.cov_compatible p Y Z dy dz (X p)
  change mvfderiv I3 G p (X p) =
    S.g.form p (S.cov Y p (X p)) (Z p) + S.g.form p (S.cov Z p (X p)) (Y p) at hg
  rw [hg] at hd
  have h₁ := S.static_ricci p (S.cov Y p (X p)) (Z p)
  change S.V p * S.ricci p (S.cov Y p (X p)) (Z p) =
    S.g.form p (S.cov Grad p (S.cov Y p (X p))) (Z p) +
      S.Λ * S.V p * S.g.form p (S.cov Y p (X p)) (Z p) at h₁
  have h₂ := S.static_ricci p (Y p) (S.cov Z p (X p))
  change S.V p * S.ricci p (Y p) (S.cov Z p (X p)) =
    S.g.form p (A p) (S.cov Z p (X p)) +
      S.Λ * S.V p * S.g.form p (Y p) (S.cov Z p (X p)) at h₂
  rw [S.g.symmetric p (S.cov Z p (X p)) (Y p),
    S.g.symmetric p (S.cov Z p (X p)) (A p)] at hd
  change S.V p * (mvfderiv I3 E p (X p) -
      S.Λ * (S.g.form p (S.cov Y p (X p)) (Z p) + S.g.form p (Y p) (S.cov Z p (X p)))) +
    (E p - S.Λ * G p) * mvfderiv I3 S.V p (X p) =
    S.g.form p (S.cov A p (X p)) (Z p) + S.g.form p (A p) (S.cov Z p (X p)) at hd
  unfold staticRicciRate
  change S.g.form p (S.cov A p (X p)) (Z p) -
    S.g.form p (S.cov Grad p (S.cov Y p (X p))) (Z p) =
    S.V p * (mvfderiv I3 E p (X p) - S.ricci p (S.cov Y p (X p)) (Z p) -
      S.ricci p (Y p) (S.cov Z p (X p))) +
      mvfderiv I3 S.V p (X p) * (E p - S.Λ * G p)
  linear_combination -hd + h₁ + h₂

/-- Exact undivided static Hessian commutator on smooth germs at all points,
including zero lapse. -/
theorem staticRicci_weighted_commutator (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) (X Y Z : Fld)
    (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) U)
    (hZ : ContMDiffOn I3 I3.tangent ∞ (T% Z) U) :
    S.V p * (staticRicciRate S X Y Z p - staticRicciRate S Y X Z p) =
      S.g.form p (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p
        (X p) (Y p) (riemannianGrad S.g S.V p)) (Z p) -
      mvfderiv I3 S.V p (X p) * (S.ricci p (Y p) (Z p) - S.Λ * S.g.form p (Y p) (Z p)) +
      mvfderiv I3 S.V p (Y p) * (S.ricci p (X p) (Z p) - S.Λ * S.g.form p (X p) (Z p)) := by
  let Grad := riemannianGrad S.g S.V
  have h₁ := staticHessian_derivative S hU hp X Y Z hY hZ
  have h₂ := staticHessian_derivative S hU hp Y X Z hX hZ
  have dx := ((hX p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have dy := ((hY p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have ht := S.cov.torsion_eq_zero_iff.mp S.cov_torsionFree dx dy
  have hd := congrArg (fun u => S.g.form p (S.cov Grad p u) (Z p)) ht
  simp only [map_sub, sub_apply] at hd
  rw [curvatureTensor_apply S.cov S.cov_smooth S.cov_torsionFree hU hp X Y Grad hX hY
    S.gradV_smooth.contMDiffOn]
  change _ = S.g.form p
    (S.cov (along S.cov Y Grad) p (X p) - S.cov (along S.cov X Grad) p (Y p) -
      S.cov Grad p (VectorField.mlieBracket I3 X Y p)) (Z p) - _ + _
  simp only [map_sub, sub_apply]
  linear_combination -h₁ + h₂ - hd

/-- The weighted Cotton structure equation of EZ2, with W = −Ric°.
The factor V is retained: there is no division by the lapse at the horizon. -/
theorem staticCotton_weighted (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) (X Y Z : Fld)
    (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) U)
    (hZ : ContMDiffOn I3 I3.tangent ∞ (T% Z) U) :
    S.V p * (staticWeylRate S X Y Z p - staticWeylRate S Y X Z p) =
      -2 * (mvfderiv I3 S.V p (X p) * staticWeyl3 S p (Y p) (Z p) -
        mvfderiv I3 S.V p (Y p) * staticWeyl3 S p (X p) (Z p)) -
      (staticWeyl3 S p (X p) (riemannianGrad S.g S.V p) * S.g.form p (Y p) (Z p) -
       staticWeyl3 S p (Y p) (riemannianGrad S.g S.V p) * S.g.form p (X p) (Z p)) := by
  rw [staticWeylRate_eq_neg_RicciRate S hU hp X Y Z hY hZ,
    staticWeylRate_eq_neg_RicciRate S hU hp Y X Z hX hZ]
  have h := staticRicci_weighted_commutator S hU hp X Y Z hX hY hZ
  rw [staticSchouten S p (X p) (Y p) (riemannianGrad S.g S.V p) (Z p)] at h
  rw [S.g.symmetric p (Y p) (riemannianGrad S.g S.V p),
    S.g.symmetric p (X p) (riemannianGrad S.g S.V p)] at h
  rw [staticGrad_pair S p (Y p), staticGrad_pair S p (X p)] at h
  simp only [staticWeyl3, sub_apply, smul_apply, smul_eq_mul]
  rw [S.g.symmetric p (X p) (riemannianGrad S.g S.V p),
    S.g.symmetric p (Y p) (riemannianGrad S.g S.V p),
    staticGrad_pair S p (X p), staticGrad_pair S p (Y p)]
  linear_combination -h

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
