/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticDivergenceSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sign-even static flux in the simple eigenline

The eigenframe sum of squares uses a current which is expressible
solely by the distinguished eigenvalue, its unit eigenline, and
the actual lapse. The weighted expression does not divide by V,
and vanishes on the horizon by the actual boundary spectrum. -/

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
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

theorem riemannianGrad_pair (g : PseudoRiemannianMetric I3 M) (f : M → ℝ) (p : M)
    (u : TangentSpace I3 p) : g.form p (riemannianGrad g f p) u = mvfderiv I3 f p u :=
  congrArg (fun L : Module.Dual ℝ (TangentSpace I3 p) => L u)
    ((g.musical p).apply_symm_apply (mfderiv I3 𝓘(ℝ,ℝ) f p).toLinearMap)

/-- The true weighted current VY of EZ2, smooth as an expression in a
positive simple eigenvalue and a local unit section of its eigenline. -/
def staticWeightedEigenCurrent (S : CompactOrientedStaticDeSitterTriple M)
    (nu : Fld) (ell : M → ℝ) : Fld :=
  fun p => (ell p ^ (2/3 : ℝ)) •
    (S.V p • (NullOptics.expansion S.cov nu p • nu p - S.cov nu p (nu p)) +
      (riemannianGrad S.g S.V p -
        S.g.form p (riemannianGrad S.g S.V p) (nu p) • nu p) +
      ((2/3 : ℝ) * S.V p / ell p) • riemannianGrad S.g ell p)

namespace StaticWeylFrame
variable {S : CompactOrientedStaticDeSitterTriple M} {U : Set M}
  (F : StaticWeylFrame S U)

theorem frameField_pair {p : M} (hp : p ∈ U) (a : Fin 3 → M → ℝ) (i : Fin 3) :
    S.g.form p (F.frameField a p) (F.e i p) = a i p := by
  simp only [frameField, map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul,
    F.orthonormal p hp, mul_ite]
  simp

/-- The source identity VX = −3 VY, on the genuine local eigenframe.
All quantities are the intrinsic fields and connection of the shell. -/
theorem current_eq_xi (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (he : 0 < F.ell 0 p) :
    staticWeightedEigenCurrent S (F.e 0) (F.ell 0) p =
      -(1/3:ℝ) • ((S.V • F.frameField F.xiCurrent) p) := by
  let J := staticWeightedEigenCurrent S (F.e 0) (F.ell 0) p
  let X := -(1/3:ℝ) • ((S.V • F.frameField F.xiCurrent) p)
  change J = X
  have hE : F.ell 0 p ^ (2/3 : ℝ) = F.ell 0 p * F.gapWeight p := by
    unfold gapWeight
    calc
      _ = F.ell 0 p ^ ((1:ℝ) + -(1/3:ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add he, Real.rpow_one]

  have hexp : NullOptics.expansion S.cov (F.e 0) p = F.h 0 1 p + F.h 0 2 p := by
    rw [F.expansion_frame hp]
    change ∑ i, F.h 0 i p = _
    rw [Fin.sum_univ_three]
    have h : F.h 0 0 p = 0 := F.connection_diag_zero hU hp 0 0
    rw [h, zero_add]
  have hgrad (i : Fin 3) : S.g.form p (riemannianGrad S.g S.V p) (F.e i p) =
      S.V p * F.v i p := by
    rw [F.v_eq_pair]
    field_simp [hV.ne']
  have hsum := F.ell_sum hp
  rw [Fin.sum_univ_three] at hsum
  have hpair (i : Fin 3) : S.g.form p J (F.e i p) = S.g.form p X (F.e i p) := by
    obtain ⟨h₀,_,_⟩ := F.ell_xi_relations hU hp hV i
    unfold J X staticWeightedEigenCurrent
    change _ = S.g.form p (-(1/3:ℝ) • (S.V p • F.frameField F.xiCurrent p)) (F.e i p)
    simp only [map_smul, smul_apply, smul_eq_mul, map_add, add_apply, map_sub, sub_apply]
    change (F.ell 0 p ^ (2/3:ℝ)) *
      (S.V p * (NullOptics.expansion S.cov (F.e 0) p * S.g.form p (F.e 0 p) (F.e i p) -
        F.connection 0 0 i p) +
      (S.g.form p (riemannianGrad S.g S.V p) (F.e i p) -
        S.g.form p (riemannianGrad S.g S.V p) (F.e 0 p) * S.g.form p (F.e 0 p) (F.e i p)) +
      ((2/3:ℝ)*S.V p / F.ell 0 p) * S.g.form p (riemannianGrad S.g (F.ell 0) p) (F.e i p)) =
        -(1/3:ℝ) * (S.V p * S.g.form p (F.frameField F.xiCurrent p) (F.e i p))
    rw [F.frameField_pair hp, hexp, hE, hgrad i, hgrad 0,
      riemannianGrad_pair, F.orthonormal p hp]
    change _ * (_ + _ + _ * F.directional i (F.ell 0) p) = _
    rw [h₀]
    have he₂ : F.ell 2 p = -F.ell 0 p - F.ell 1 p := by linarith
    fin_cases i <;> simp [xiCurrent, gapFactor, xiGap, xi,
      F.connection_diag_zero hU hp 0 0]
    · rw [he₂]
      field_simp [he.ne']
      ring
    · rw [show F.connection 0 0 1 p = -F.h 1 0 p from F.connection_skew hU hp 0 0 1,
        he₂]
      field_simp [he.ne']
      ring
    · rw [show F.connection 0 0 2 p = -F.h 2 0 p from F.connection_skew hU hp 0 0 2,
        he₂]
      field_simp [he.ne']
      ring
  calc
    J = ∑ i, S.g.form p J (F.e i p) • F.e i p := (F.sum_frame p hp J).symm
    _ = ∑ i, S.g.form p X (F.e i p) • F.e i p :=
      Finset.sum_congr rfl (fun i _ => by rw [hpair i])
    _ = X := F.sum_frame p hp X

end StaticWeylFrame

/-- Actual sign-invariance at a point. The covariant derivative is evaluated
on genuine differentiable sections; arbitrary discontinuous sign changes
are not permitted. -/
theorem staticWeightedEigenCurrent_neg (S : CompactOrientedStaticDeSitterTriple M)
    (nu : Fld) (ell : M → ℝ) (p : M) (hnu : MDifferentiableAt I3 I3.tangent (T% nu) p) :
    staticWeightedEigenCurrent S (-nu) ell p = staticWeightedEigenCurrent S nu ell p := by
  have he : (-nu) = (fun _ : M => (-1:ℝ)) • nu := by
    funext q
    change -nu q = (-1:ℝ) • nu q
    simp
  have hd : S.cov (-nu) p = -S.cov nu p := by
    rw [he, S.cov.isCovariantDerivativeOnUniv.leibniz hnu mdifferentiableAt_const]
    simp [mvfderiv_const]
  have ht : NullOptics.expansion S.cov (-nu) p = -NullOptics.expansion S.cov nu p := by
    unfold NullOptics.expansion
    rw [hd]
    simp
  unfold staticWeightedEigenCurrent
  rw [ht, hd]
  simp

/-- On an actual horizon the nonzero gradient is parallel to every
positive-eigenvalue unit section of W. -/
theorem staticBoundary_grad_eq_normal_projection (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p ∈ I3.boundary M)
    (nu : TangentSpace I3 p) {ell : ℝ} (he : 0 < ell)
    (hn : S.g.form p nu nu = 1)
    (hw : ∀ u, staticWeyl3 S p nu u = ell * S.g.form p nu u) :
    riemannianGrad S.g S.V p =
      S.g.form p (riemannianGrad S.g S.V p) nu • nu := by
  let g := S.g.form p
  let W := staticWeyl3 S p
  let B := riemannianGrad S.g S.V p
  let b := g B B
  let l := W B B / b
  obtain ⟨hb,hl,_,hform⟩ := staticBoundary_Weyl_simple_normal S hgap hp
  change 0 < b at hb
  change 0 < l at hl
  change ∀ u v, W u v = (3*l/(2*b))*g B u*g B v-l/2*g u v at hform
  change B = g B nu • nu
  have hn' : g nu nu = 1 := hn
  have hW : W nu nu = ell := by simpa [hn] using hw nu
  have hne : g B nu ≠ 0 := by
    intro h
    have hz := hform nu nu
    rw [hW, h, hn'] at hz
    linarith
  let t := B - g B nu • nu
  have hgt : g nu t = 0 := by
    change g nu (B - g B nu • nu) = 0
    rw [map_sub, map_smul, S.g.symmetric p nu B, hn']
    simp
    change g B nu - g B nu = 0
    ring
  have ht := hform nu t
  change ∀ u, W nu u = ell * g nu u at hw
  rw [hw t, hgt] at ht
  have hp' : 0 < 3*l/(2*b) := by positivity
  have hBt : g B t = 0 := by
    have hz : (3*l/(2*b))*g B nu*g B t = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hp'.ne' hne)
  have hzero : g t t = 0 := by
    change g (B - g B nu • nu) t = 0
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    rw [hgt, hBt]
    ring
  have htz : t = 0 := by
    by_contra h
    exact (S.riemannian p t h).ne' hzero
  exact sub_eq_zero.mp htz

theorem staticWeightedEigenCurrent_boundary_zero (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p ∈ I3.boundary M)
    (nu : Fld) (ell : M → ℝ) (he : 0 < ell p)
    (hn : S.g.form p (nu p) (nu p) = 1)
    (hw : ∀ u, staticWeyl3 S p (nu p) u = ell p * S.g.form p (nu p) u) :
    staticWeightedEigenCurrent S nu ell p = 0 := by
  unfold staticWeightedEigenCurrent
  have hh := sub_eq_zero.mpr (staticBoundary_grad_eq_normal_projection S hgap hp (nu p) he hn hw)
  rw [S.V_zero_boundary p hp, hh]
  simp

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
