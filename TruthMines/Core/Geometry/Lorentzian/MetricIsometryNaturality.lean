/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Expansion
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Ring

/-! # Naturality of the Levi-Civita connection under a metric isometry

Naturality of the Levi-Civita connection is the classical result of
John M. Lee, *Introduction to Riemannian Manifolds* (2nd edition),
Proposition 5.13. The source and target here may have different smooth
models with corners, and allow nondegenerate indefinite metrics.
A smooth same-dimensional map preserving the metric on tangent vectors
has an invertible differential by nondegeneracy. The genuine connection
intertwining then follows directly from the six-term Koszul formula
and the naturality of the Lie bracket under the native vector-field
pullback. In particular this proof does not require an inverse map
between neighborhoods at boundary points.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set FiberBundle
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric

variable {E H E' H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

variable (g : PseudoRiemannianMetric I M) (g' : PseudoRiemannianMetric J N)
    (f : M → N)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (hmetric : ∀ p v w, g.form p v w =
      g'.form (f p) (mfderiv I J f p v) (mfderiv I J f p w))

include g g' hdim hmetric

/-- In equal dimension the differential of a metric-preserving map
is invertible by nondegeneracy of the source metric. -/
theorem mfderiv_isInvertible_of_metric_isometry (p : M) :
    (mfderiv I J f p).IsInvertible := by
  let T := (mfderiv I J f p).toLinearMap
  have hinj : Function.Injective T := by
    intro u v h
    apply g.eq_of_form_eq
    intro z
    rw [hmetric p u z,hmetric p v z]
    change g'.form (f p) (T u) (T z) = g'.form (f p) (T v) (T z)
    rw [h]
  have hd : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ (TangentSpace J (f p)) := hdim
  refine ⟨(LinearEquiv.ofBijective T ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- Levi-Civita naturality for the actual pullback of a differentiable
vector field under a smooth same-dimensional metric isometry. This
includes a map from a manifold with boundary to its ambient manifold. -/
theorem covariantDerivative_mpullback_of_metric_isometry
    (hf : ContMDiff I J ∞ f)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (D' : CovariantDerivative J E' (TangentSpace J : N → Type _))
    (hc : g.Compatible D) (ht : D.torsion = 0)
    (hc' : g'.Compatible D') (ht' : D'.torsion = 0)
    (p : M) (W : TangentField J N) (hW : MDiffAt (T% W) (f p))
    (v : TangentSpace I p) :
    mfderiv I J f p (D (VectorField.mpullback I J f W) p v) =
      D' W (f p) (mfderiv I J f p v) := by
  let pull (Y : TangentField J N) : TangentField I M := VectorField.mpullback I J f Y
  have hinv (x : M) : (mfderiv I J f x).IsInvertible :=
    g.mfderiv_isInvertible_of_metric_isometry g' f hdim hmetric x
  have hpush (Y : TangentField J N) (x : M) :
      mfderiv I J f x (pull Y x) = Y (f x) :=
    (hinv x).self_apply_inverse _
  have hPB (Y : TangentField J N) (hY : MDiffAt (T% Y) (f p)) :
      MDiffAt (T% (pull Y)) p :=
    hY.mpullback_vectorField (hf p) (hinv p) (by simp)
  have hpair (Y Z : TangentField J N) :
      g.pairField (pull Y) (pull Z) = g'.pairField Y Z ∘ f := by
    funext x
    change g.form x (pull Y x) (pull Z x) = g'.form (f x) (Y (f x)) (Z (f x))
    rw [hmetric x,hpush,hpush]
  have hrate (X Y Z : TangentField J N) (hY : MDiffAt (T% Y) (f p))
      (hZ : MDiffAt (T% Z) (f p)) :
      g.metricRate (pull X) (pull Y) (pull Z) p = g'.metricRate X Y Z (f p) := by
    unfold metricRate
    rw [hpair Y Z,mfderiv_comp_apply p (g'.pairField_mdifferentiableAt Y Z (f p) hY hZ)
      ((hf p).mdifferentiableAt (by simp)) (pull X p),hpush]
  let : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  let : IsManifold J (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold J 2 N)
  have hbr (X Y Z : TangentField J N) (hX : MDiffAt (T% X) (f p))
      (hY : MDiffAt (T% Y) (f p)) :
      g.form p (VectorField.mlieBracket I (pull X) (pull Y) p) (pull Z p) =
        g'.form (f p) (VectorField.mlieBracket J X Y (f p)) (Z (f p)) := by
    have h : pull (VectorField.mlieBracket J X Y) p =
        VectorField.mlieBracket I (pull X) (pull Y) p :=
      VectorField.mpullback_mlieBracket (I := I) (I' := J) hX hY (hf p) (by simp)
    rw [← h,hmetric p,hpush,hpush]
  change mfderiv I J f p (D (pull W) p v) = D' W (f p) (mfderiv I J f p v)
  apply g'.eq_of_local_koszul_tests (f p)
  intro Z hZ
  let V := FiberBundle.extend E' (mfderiv I J f p v)
  have hV : MDiffAt (T% V) (f p) :=
    FiberBundle.mdifferentiableAt_extend J E' (mfderiv I J f p v)
  have hV0 : V (f p) = mfderiv I J f p v := FiberBundle.extend_apply_self E' _
  have hpV : pull V p = v := by
    change (mfderiv I J f p).inverse (V (f p)) = v
    rw [hV0,(hinv p).inverse_apply_self]
  have h := g.koszul D hc ht p (pull V) (pull W) (pull Z)
    (hPB V hV) (hPB W hW) (hPB Z hZ)
  rw [hrate V W Z hW hZ,hrate W Z V hZ hV,hrate Z V W hV hW,
    hbr W Z V hW hZ,hbr V Z W hV hZ,hbr V W Z hV hW] at h
  rw [hpV,hmetric p,hpush] at h
  have h' := g'.koszul D' hc' ht' (f p) V W Z hV hW hZ
  rw [hV0] at h h'
  exact h.trans h'.symm

/-- The genuine divergence is invariant under the same smooth metric
isometry, by conjugation of the covariant derivative through the
invertible tangent map. -/
theorem divergence_mpullback_of_metric_isometry
    (hf : ContMDiff I J ∞ f)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (D' : CovariantDerivative J E' (TangentSpace J : N → Type _))
    (hc : g.Compatible D) (ht : D.torsion = 0)
    (hc' : g'.Compatible D') (ht' : D'.torsion = 0)
    (p : M) (W : TangentField J N) (hW : MDiffAt (T% W) (f p)) :
    NullOptics.expansion D (VectorField.mpullback I J f W) p =
      NullOptics.expansion D' W (f p) := by
  obtain ⟨e,he⟩ := g.mfderiv_isInvertible_of_metric_isometry g' f hdim hmetric p
  have hconj : e.toLinearEquiv.conj (D (VectorField.mpullback I J f W) p).toLinearMap =
      (D' W (f p)).toLinearMap := by
    apply LinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply]
    change e (D (VectorField.mpullback I J f W) p (e.symm (e w))) =
      D' W (f p) (e w)
    rw [e.symm_apply_apply]
    have h := g.covariantDerivative_mpullback_of_metric_isometry g' f hdim hmetric hf
      D D' hc ht hc' ht' p W hW w
    rw [← he] at h
    exact h
  rw [NullOptics.expansion,NullOptics.expansion,← hconj,LinearMap.trace_conj']

end TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
end
