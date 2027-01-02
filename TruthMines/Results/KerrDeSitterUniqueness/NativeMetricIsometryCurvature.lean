/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.MetricIsometryNaturality
public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor

/-! # Curvature under a genuine metric isometry between smooth models

This is the curvature-commutator and trace consequence of the Levi-Civita
naturality theorem (Lee, Introduction to Riemannian Manifolds, second edition,
Proposition 5.13). The same-model Lorentzian argument is already present in
`MGHD.IsometryRigidity`; here the two original models need not coincide.
The map's actual differential intertwines the intrinsic curvature tensors.
No charted-space or tangent-space identifications are substituted for it.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Set FiberBundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.KerrDeSitterUniqueness.MetricIsometry

variable {E H E' H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ N]

variable (g : PseudoRiemannianMetric I M) (g' : PseudoRiemannianMetric J N)
  (f : M → N) (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
  (hmetric : ∀ p v w, g.form p v w =
    g'.form (f p) (mfderiv I J f p v) (mfderiv I J f p w))
  (hf : ContMDiff I J ∞ f)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (D' : CovariantDerivative J E' (TangentSpace J : N → Type _))
  (hc : g.Compatible D) (ht : D.torsion = 0)
  (hc' : g'.Compatible D') (ht' : D'.torsion = 0)
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
  (hs' : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn E' ∞ D'.toFun U)

local notation "Field" => PseudoRiemannianMetric.TangentField I M
local notation "Field'" => PseudoRiemannianMetric.TangentField J N
local notation "pull" => VectorField.mpullback I J f
open CurvatureOperator

include g g' hdim hmetric hf hc ht hc' ht' hs hs'

/-- Naturality of the actual covariant curvature commutator on pulled-back
smooth field germs. -/
private theorem curvature_mpullback {U : Set N} (hU : IsOpen U)
    (p : M) (hp : f p ∈ U) (X Y Z : Field')
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (hZ : CMDiff[U] ∞ (T% Z)) :
    mfderiv I J f p (curvature D (pull X) (pull Y) (pull Z) p) =
      curvature D' X Y Z (f p) := by
  let V := f ⁻¹' U
  have hV : IsOpen V := hU.preimage hf.continuous
  have hpV : p ∈ V := hp
  have hinv (q : M) : (mfderiv I J f q).IsInvertible :=
    g.mfderiv_isInvertible_of_metric_isometry g' f hdim hmetric q
  have hpush (W : Field') (q : M) :
      mfderiv I J f q (pull W q) = W (f q) :=
    (hinv q).self_apply_inverse _
  have hPB (W : Field') (hW : CMDiff[U] ∞ (T% W)) :
      CMDiff[V] ∞ (T% (pull W)) :=
    hW.mpullback_vectorField_preimage hf (fun q _ => hinv q) (by simp)
  have hmd' (W : Field') (hW : CMDiff[U] ∞ (T% W)) :
      MDiffAt (T% W) (f p) :=
    (hW.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hfirst (A B : Field') (hB : CMDiff[U] ∞ (T% B)) :
      along D (pull A) (pull B) =ᶠ[𝓝 p] pull (along D' A B) := by
    filter_upwards [hV.mem_nhds hpV] with q hq
    have h := g.covariantDerivative_mpullback_of_metric_isometry g' f hdim hmetric hf
      D D' hc ht hc' ht' q B
      ((hB.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)) (pull A q)
    rw [hpush] at h
    change D (pull B) q (pull A q) = (mfderiv I J f q).inverse (D' B (f q) (A (f q)))
    rw [← h, (hinv q).inverse_apply_self]
  have hstep (A B C : Field') (hB : CMDiff[U] ∞ (T% B))
      (hC : CMDiff[U] ∞ (T% C)) :
      mfderiv I J f p (along D (pull A) (along D (pull B) (pull C)) p) =
        along D' A (along D' B C) (f p) := by
    have hBC : MDiffAt (T% (along D' B C)) (f p) :=
      (covAction_mdifferentiable D' hU (hs' U hU) hp C hC).clm_bundle_apply (hmd' B hB)
    have hlocal : MDiffAt (T% (along D (pull B) (pull C))) p :=
      (covAction_mdifferentiable D hV (hs V hV) hpV (pull C) (hPB C hC)).clm_bundle_apply
        ((hPB B hB).contMDiffAt (hV.mem_nhds hpV) |>.mdifferentiableAt (by simp))
    have hpull : MDiffAt (T% (pull (along D' B C))) p :=
      hBC.mpullback_vectorField (hf p) (hinv p) (by simp)
    have heq := D.isCovariantDerivativeOn.congr_of_eventuallyEq hlocal hpull
      Filter.univ_mem (hfirst B C hC)
    unfold along at *
    rw [heq]
    have h := g.covariantDerivative_mpullback_of_metric_isometry g' f hdim hmetric hf
      D D' hc ht hc' ht' p (fun q => D' C q (B q)) hBC (pull A p)
    simpa only [hpush] using h
  let : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  let : IsManifold J (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold J 2 N)
  have hb := VectorField.mpullback_mlieBracket (I := I) (I' := J)
    (hmd' X hX) (hmd' Y hY) (hf p) (by simp)
  have hbr :
      mfderiv I J f p (along D (VectorField.mlieBracket I (pull X) (pull Y)) (pull Z) p) =
        along D' (VectorField.mlieBracket J X Y) Z (f p) := by
    unfold along
    rw [← hb]
    have h := g.covariantDerivative_mpullback_of_metric_isometry g' f hdim hmetric hf
      D D' hc ht hc' ht' p Z (hmd' Z hZ) (pull (VectorField.mlieBracket J X Y) p)
    simpa only [hpush] using h
  simp only [curvature, Pi.sub_apply, map_sub, hstep X Y Z hY hZ, hstep Y X Z hX hZ, hbr]

/-- Actual intrinsic curvature is intertwined by the differential, even when
the original source and target models are different. -/
theorem curvatureTensor_of_metric_isometry (p : M) (u v w : TangentSpace I p) :
    curvatureTensor D' hs' ht' (f p)
      (mfderiv I J f p u) (mfderiv I J f p v) (mfderiv I J f p w) =
    mfderiv I J f p (curvatureTensor D hs ht p u v w) := by
  let X := extend E' (mfderiv I J f p u)
  let Y := extend E' (mfderiv I J f p v)
  let Z := extend E' (mfderiv I J f p w)
  have hev (a : TangentSpace J (f p)) :
      ∀ᶠ q in 𝓝 (f p), ContMDiffAt J J.tangent ∞
        (fun z => TotalSpace.mk' E' z (extend E' a z)) q := by
    obtain ⟨s,h,smooth⟩ := exists_contMDiffOn_extend (k := ∞) J E' a
    have hm : f p ∈ interior s := mem_interior_iff_mem_nhds.mpr h
    filter_upwards [isOpen_interior.mem_nhds hm] with q hq
    exact (smooth q (interior_subset hq)).contMDiffAt (mem_interior_iff_mem_nhds.mp hq)
  obtain ⟨U,hsub,hU,hp⟩ := mem_nhds_iff.mp
    ((hev (mfderiv I J f p u)).and ((hev (mfderiv I J f p v)).and (hev (mfderiv I J f p w))))
  have hX : CMDiff[U] ∞ (T% X) := fun q hq => (hsub hq).1.contMDiffWithinAt
  have hY : CMDiff[U] ∞ (T% Y) := fun q hq => (hsub hq).2.1.contMDiffWithinAt
  have hZ : CMDiff[U] ∞ (T% Z) := fun q hq => (hsub hq).2.2.contMDiffWithinAt
  have hinv (q : M) : (mfderiv I J f q).IsInvertible :=
    g.mfderiv_isInvertible_of_metric_isometry g' f hdim hmetric q
  have hPB (A : Field') (hA : CMDiff[U] ∞ (T% A)) :
      CMDiff[f ⁻¹' U] ∞ (T% (pull A)) :=
    hA.mpullback_vectorField_preimage hf (fun q _ => hinv q) (by simp)
  have htarget := curvatureTensor_apply D' hs' ht' hU hp X Y Z hX hY hZ
  have hsource := curvatureTensor_apply D hs ht (hU.preimage hf.continuous)
    (show p ∈ f ⁻¹' U from hp) (pull X) (pull Y) (pull Z) (hPB X hX) (hPB Y hY) (hPB Z hZ)
  have hXv : X (f p) = mfderiv I J f p u := extend_apply_self E' _
  have hYv : Y (f p) = mfderiv I J f p v := extend_apply_self E' _
  have hZv : Z (f p) = mfderiv I J f p w := extend_apply_self E' _
  have hXu : pull X p = u := by
    change (mfderiv I J f p).inverse (X (f p)) = u
    rw [hXv, (hinv p).inverse_apply_self]
  have hYu : pull Y p = v := by
    change (mfderiv I J f p).inverse (Y (f p)) = v
    rw [hYv, (hinv p).inverse_apply_self]
  have hZu : pull Z p = w := by
    change (mfderiv I J f p).inverse (Z (f p)) = w
    rw [hZv, (hinv p).inverse_apply_self]
  rw [hXv,hYv,hZv] at htarget
  rw [hXu,hYu,hZu] at hsource
  rw [htarget,hsource]
  exact (curvature_mpullback g g' f hdim hmetric hf D D' hc ht hc' ht' hs hs'
    hU p hp X Y Z hX hY hZ).symm

/-- Ricci is preserved by the actual differential; its two tangent slots use
the native trace convention `Ric(u,v) = tr (w ↦ R(w,v)u)`. -/
theorem ricciTensor_of_metric_isometry (p : M) (u v : TangentSpace I p) :
    ricciTensor D' hs' ht' (f p) (mfderiv I J f p u) (mfderiv I J f p v) =
      ricciTensor D hs ht p u v := by
  obtain ⟨e,he⟩ := g.mfderiv_isInvertible_of_metric_isometry g' f hdim hmetric p
  let L := e.toLinearEquiv
  have hconj :
      (((curvatureTensor D' hs' ht' (f p)).flip (mfderiv I J f p v)).flip
          (mfderiv I J f p u)).toLinearMap =
      L.conj (((curvatureTensor D hs ht p).flip v).flip u).toLinearMap := by
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := L.surjective z
    rw [LinearEquiv.conj_apply]
    change curvatureTensor D' hs' ht' (f p) (e a) (mfderiv I J f p v)
        (mfderiv I J f p u) = e (curvatureTensor D hs ht p (e.symm (e a)) v u)
    rw [e.symm_apply_apply]
    have h := curvatureTensor_of_metric_isometry g g' f hdim hmetric hf
      D D' hc ht hc' ht' hs hs' p a v u
    rw [← he] at h
    rw [← he]
    exact h
  change LinearMap.trace ℝ (TangentSpace J (f p))
      (((curvatureTensor D' hs' ht' (f p)).flip (mfderiv I J f p v)).flip
        (mfderiv I J f p u)).toLinearMap =
    LinearMap.trace ℝ (TangentSpace I p) (((curvatureTensor D hs ht p).flip v).flip u).toLinearMap
  rw [hconj, LinearMap.trace_conj']

end TruthMines.Results.KerrDeSitterUniqueness.MetricIsometry
end
