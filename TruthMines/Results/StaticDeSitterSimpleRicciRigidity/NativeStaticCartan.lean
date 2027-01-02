/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenframe
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Native Cartan equations for the static eigenframe

Expand the true curvature commutator using the genuine covariant
derivatives, bracket, and metric compatibility. The lapse rate comes
from the original intrinsic static Hessian. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

namespace StaticWeylFrame
variable {S : CompactOrientedStaticDeSitterTriple M} {U : Set M}
  (F : StaticWeylFrame S U)

local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

private theorem fin3_sum_distinct (f : Fin 3 → ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all only [Fin.isValue, ne_eq, Fin.reduceFinMk, not_true_eq_false] <;> ring

theorem frame_pair_sum {p : M} (hp : p ∈ U) (u v : TangentSpace I3 p) :
    S.g.form p u v = ∑ i, S.g.form p u (F.e i p) * S.g.form p v (F.e i p) := by
  calc
    _ = S.g.form p (∑ i, S.g.form p u (F.e i p) • F.e i p) v :=
      congrArg (fun w => S.g.form p w v) (F.sum_frame p hp u).symm
    _ = _ := by
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl (fun i _ => by rw [S.g.symmetric p (F.e i p) v])

theorem connection_smooth (hU : IsOpen U) (i j k : Fin 3) :
    ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (F.connection i j k) U := by
  have ha := CurvatureHessian.along_contMDiffOn S.cov S.cov_smooth hU
    (F.e i) (F.e j) (F.smooth i) (F.smooth j)
  intro p hp
  have hs := (S.g.smooth_form p).clm_bundle_apply₂
    ((ha p hp).contMDiffAt (hU.mem_nhds hp))
    ((F.smooth k p hp).contMDiffAt (hU.mem_nhds hp))
  exact ((Bundle.contMDiffAt_section p).mp hs).contMDiffWithinAt

theorem h_smooth (hU : IsOpen U) (i j : Fin 3) :
    ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (F.h i j) U := F.connection_smooth hU j i j

private theorem directional_connection_skew (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (l i j k : Fin 3) :
    F.directional l (F.connection i j k) p =
      -F.directional l (F.connection i k j) p := by
  have he : F.connection i j k =ᶠ[𝓝 p] -F.connection i k j := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact F.connection_skew hU hq i j k
  unfold directional
  rw [show mvfderiv I3 (F.connection i j k) p =
    mvfderiv I3 (-F.connection i k j) p from he.mfderiv_eq, mvfderiv_neg, neg_apply]

def sectional (i j : Fin 3) (p : M) : ℝ :=
  S.g.form p (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p
    (F.e i p) (F.e j p) (F.e j p)) (F.e i p)

theorem sectional_eq (_hU : IsOpen U) {p : M} (hp : p ∈ U) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F.sectional i j p = S.Λ / 3 + F.ell k p := by
  unfold sectional
  rw [staticSchouten S p, F.orthonormal p hp, F.orthonormal p hp,
    F.orthonormal p hp, F.orthonormal p hp]
  have hi := F.Weyl_diagonal hp i i
  have hj := F.Weyl_diagonal hp j j
  simp only [ite_true, staticWeyl3, sub_apply, smul_apply, smul_eq_mul,
    F.orthonormal p hp] at hi hj
  have hsum := F.ell_sum_distinct hp hij hik hjk
  simp only [hij, Ne.symm hij, ite_false, ite_true, mul_one, mul_zero, sub_zero]
  linarith

/-- Cartan's sectional equation before reduction of the three-dimensional
finite sums. This is the true connection curvature, not assigned frame jets. -/
theorem sectional_connection_sum (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (i j : Fin 3) :
    F.sectional i j p =
      F.directional i (F.connection j j i) p -
      F.directional j (F.connection i j i) p -
      (∑ k, F.connection j j k p * F.connection i i k p) +
      (∑ k, F.connection i j k p * F.connection j i k p) -
      ∑ k, (F.connection i j k p - F.connection j i k p) * F.connection k j i p := by
  let A : Fin 3 → Fin 3 → Fld := fun a b => along S.cov (F.e a) (F.e b)
  have ha (a b : Fin 3) := CurvatureHessian.along_contMDiffOn S.cov S.cov_smooth hU
    (F.e a) (F.e b) (F.smooth a) (F.smooth b)
  have md (k : Fin 3) := ((F.smooth k p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have mda (a b : Fin 3) := ((ha a b p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hf (a b c d : Fin 3) :
      F.directional a (F.connection b c d) p =
        S.g.form p (S.cov (A b c) p (F.e a p)) (F.e d p) +
        ∑ k, F.connection b c k p * F.connection a d k p := by
    have hx := S.cov_compatible p (A b c) (F.e d) (mda b c) (md d) (F.e a p)
    change F.directional a (F.connection b c d) p = _ at hx
    rw [S.g.symmetric p (S.cov (F.e d) p (F.e a p)) (A b c p),
      F.frame_pair_sum hp (A b c p) (S.cov (F.e d) p (F.e a p))] at hx
    exact hx
  have htor := S.cov.torsion_eq_zero_iff.mp S.cov_torsionFree (md i) (md j)
  have hb : VectorField.mlieBracket I3 (F.e i) (F.e j) p =
      ∑ k, (F.connection i j k p - F.connection j i k p) • F.e k p := by
    rw [← htor, ← F.sum_frame p hp (S.cov (F.e j) p (F.e i p) - S.cov (F.e i) p (F.e j p))]
    simp only [map_sub, sub_apply, connection]
  have hb' : S.g.form p (S.cov (F.e j) p (VectorField.mlieBracket I3 (F.e i) (F.e j) p))
      (F.e i p) = ∑ k, (F.connection i j k p - F.connection j i k p) * F.connection k j i p := by
    rw [hb, map_sum]
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, connection]
  unfold sectional
  rw [curvatureTensor_apply S.cov S.cov_smooth S.cov_torsionFree hU hp (F.e i) (F.e j)
    (F.e j) (F.smooth i) (F.smooth j) (F.smooth j)]
  change S.g.form p (S.cov (A j j) p (F.e i p) -
    S.cov (A i j) p (F.e j p) -
    S.cov (F.e j) p (VectorField.mlieBracket I3 (F.e i) (F.e j) p)) (F.e i p) = _
  simp only [map_sub, sub_apply]
  rw [hb']
  linear_combination -(hf i j j i) + hf j i j i

/-- The literal sectional structure equation in EZ2, Step 2. -/
theorem sectional_h_equation (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F.directional i (F.h i j) p + F.directional j (F.h j i) p =
      -F.sectional i j p - (F.h i j p)^2 - (F.h j i p)^2 -
        F.h k i p * F.h k j p + F.connection i j k p * F.connection j i k p +
        F.connection k i j p * (F.connection i j k p - F.connection j i k p) := by
  have H := F.sectional_connection_sum hU hp i j
  rw [F.directional_connection_skew hU hp i j j i] at H
  rw [fin3_sum_distinct _ hij hik hjk, fin3_sum_distinct _ hij hik hjk,
    fin3_sum_distinct _ hij hik hjk] at H
  rw [F.connection_diag_zero hU hp i i, F.connection_diag_zero hU hp j j,
    F.connection_diag_zero hU hp i j, F.connection_diag_zero hU hp j i,
    F.connection_skew hU hp j j i, F.connection_skew hU hp j j k,
    F.connection_skew hU hp i i k, F.connection_skew hU hp k j i] at H
  change F.sectional i j p =
    -F.directional i (F.h i j) p - F.directional j (F.h j i) p - _ + _ - _ at H
  have he₁ : F.connection i j i p = F.h j i p := rfl
  have he₂ : F.connection j i j p = F.h i j p := rfl
  have he₃ : F.connection i k i p = F.h k i p := rfl
  have he₄ : F.connection j k j p = F.h k j p := rfl
  rw [he₁,he₂,he₃,he₄] at H
  linear_combination H

/-- Positive-lapse component of the true gradient, expressed by its
metric pairing. This smooth formula is used only where the denominator
is nonzero. -/
theorem v_eq_pair (i : Fin 3) (p : M) :
    F.v i p = S.g.form p (riemannianGrad S.g S.V p) (F.e i p) / S.V p := by
  unfold v directional
  rw [staticGrad_pair]

theorem v_mdifferentiableAt (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : S.V p ≠ 0) (i : Fin 3) :
    MDifferentiableAt I3 𝓘(ℝ,ℝ) (F.v i) p := by
  let B := riemannianGrad S.g S.V
  have hp' := ((F.smooth i p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hB := (S.gradV_smooth p).mdifferentiableAt (by simp)
  have hd := S.g.pairField_mdifferentiableAt B (F.e i) p hB hp'
  have he : F.v i = S.g.pairField B (F.e i) / S.V := funext (F.v_eq_pair i)
  rw [he]
  exact hd.div ((S.V_smooth p).mdifferentiableAt (by simp)) hV

/-- The true diagonal logarithmic lapse derivative in the moving frame,
from the static Hessian equation and the ordinary quotient rule. -/
theorem v_directional_diag (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (i : Fin 3) :
    F.directional i (F.v i) p =
      -(F.ell i p + S.Λ/3) - (F.v i p)^2 +
        ∑ j, F.v j p * F.connection i i j p := by
  let B := riemannianGrad S.g S.V
  let A := S.g.pairField B (F.e i)
  have hB := (S.gradV_smooth p).mdifferentiableAt (by simp)
  have he := ((F.smooth i p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd := S.g.pairField_mdifferentiableAt B (F.e i) p hB he
  have hv := (S.V_smooth p).mdifferentiableAt (by simp)
  have hvi := F.v_mdifferentiableAt hU hp hV.ne' i
  have hprod : A =ᶠ[𝓝 p] S.V * F.v i := by
    filter_upwards [(S.V_smooth.continuous.continuousAt.eventually_ne hV.ne')] with q hq
    rw [Pi.mul_apply, F.v_eq_pair]
    change (S.g.form q (B q) (F.e i q)) = S.V q * (S.g.form q (B q) (F.e i q) / S.V q)
    field_simp
  have hf := S.cov_compatible p B (F.e i) hB he (F.e i p)
  change mvfderiv I3 A p (F.e i p) =
    S.g.form p (S.cov B p (F.e i p)) (F.e i p) +
      S.g.form p (S.cov (F.e i) p (F.e i p)) (B p) at hf
  rw [show mvfderiv I3 A p = mvfderiv I3 (S.V * F.v i) p from hprod.mfderiv_eq,
    mvfderiv_mul hv hvi, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hf
  have hess := S.static_ricci p (F.e i p) (F.e i p)
  have hW := F.Weyl_diagonal hp i i
  simp only [ite_true, staticWeyl3, sub_apply, smul_apply, smul_eq_mul,
    F.orthonormal p hp] at hW
  rw [F.orthonormal p hp] at hess
  simp only [ite_true, mul_one] at hess
  rw [F.frame_pair_sum hp (S.cov (F.e i) p (F.e i p)) (B p)] at hf
  have hf' : ∑ j, S.g.form p (S.cov (F.e i) p (F.e i p)) (F.e j p) *
      S.g.form p (B p) (F.e j p) = S.V p * ∑ j, F.v j p * F.connection i i j p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [F.v_eq_pair]
    change F.connection i i j p * S.g.form p (B p) (F.e j p) = _
    field_simp [hV.ne']
    rfl
  rw [hf'] at hf
  change (S.V p * F.directional i (F.v i) p + F.v i p * F.directional i S.V p) = _ at hf
  have hVi : F.directional i S.V p = S.V p * F.v i p := by
    unfold v
    field_simp [hV.ne']
  rw [hVi] at hf
  apply mul_left_cancel₀ hV.ne'
  change S.V p * S.ricci p (F.e i p) (F.e i p) =
    S.g.form p (S.cov B p (F.e i p)) (F.e i p) + S.Λ * S.V p at hess
  linear_combination hf - hess - S.V p * hW

end StaticWeylFrame
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
