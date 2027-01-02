/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInteriorAtlas
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineBoundary
public import TruthMines.Core.Geometry.Lorentzian.MetricIsometryNaturality

/-! # Actual metric and conformal parallel vector field on the open interior -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticInterior
variable {N : Type*} [TopologicalSpace N] [ChartedSpace HalfSpace3 N] [IsManifold I3 ∞ N]
local notation "A" => StaticInterior N
local notation "I₀" => 𝓘(ℝ,Euc3)
local notation "Bilin" => (Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ)

def pullbackForm (g : PseudoRiemannianMetric I3 N) (p : A) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  (g.form (val p)).bilinearComp (mfderiv I₀ I3 val p) (mfderiv I₀ I3 val p)

private theorem smooth_bilinearComp (B : A→Bilin) (D : A→Euc3 →L[ℝ] Euc3)
    (p : A) (hB : ContMDiffAt I₀ 𝓘(ℝ,Bilin) ∞ B p)
    (hD : ContMDiffAt I₀ 𝓘(ℝ,Euc3 →L[ℝ] Euc3) ∞ D p) :
    ContMDiffAt I₀ 𝓘(ℝ,Bilin) ∞ (fun q=>(B q).bilinearComp (D q) (D q)) p := by
  let flip : Bilin →L[ℝ] Bilin :=
    (ContinuousLinearMap.flipₗᵢ ℝ Euc3 Euc3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hflip (x : Bilin) : ContMDiffAt 𝓘(ℝ,Bilin) 𝓘(ℝ,Bilin) ∞ flip x := by
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Bilin=>flip y) := by fun_prop
    exact hd.contDiffAt.contMDiffAt
  have h₁ := hB.clm_comp hD
  have h₂ := (hflip _).comp p h₁
  have h₃ := h₂.clm_comp hD
  exact (hflip _).comp p h₃

/-- Smoothness of the actual bilinear pullback follows from its true
coordinate transformation, with both tangent trivializations visible. -/
theorem pullbackForm_smooth (g : PseudoRiemannianMetric I3 N) :
    ContMDiff I₀ ((I₀).prod 𝓘(ℝ,Bilin)) ∞
      (fun p : A=>TotalSpace.mk' Bilin
        (E:=fun q : A=>TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
        p (pullbackForm g p)) := by
  intro p
  rw [Bundle.contMDiffAt_section]
  let t := trivializationAt Euc3 (TangentSpace I₀) p
  let a := trivializationAt Euc3 (TangentSpace I3) (val p)
  let B (q : A) : Bilin := ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3)
      (Euc3 →L[ℝ] ℝ) (fun z : N=>TangentSpace I3 z →L[ℝ] ℝ)
      (val p) (val q) (val p) (val q) (g.form (val q))
  let D := inTangentCoordinates I₀ I3 id val (mfderiv I₀ I3 val) p
  have hB : ContMDiffAt I₀ 𝓘(ℝ,Bilin) ∞ B p :=
    ((Bundle.contMDiffAt_section (val p)).mp (g.smooth_form (val p))).comp p (val_smooth p)
  have hD : ContMDiffAt I₀ 𝓘(ℝ,Euc3 →L[ℝ] Euc3) ∞ D p :=
    (val_smooth p).mfderiv_const (m:=∞) (by simp)
  have hs := smooth_bilinearComp B D p hB hD
  apply hs.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt Euc3 _ p),
    val_continuous.continuousAt.eventually
      (a.open_baseSet.mem_nhds (mem_baseSet_trivializationAt Euc3 _ (val p)))] with q hq ha
  ext u v
  change (ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I₀)
    (Euc3 →L[ℝ] ℝ) (fun z : A=>TangentSpace I₀ z →L[ℝ] ℝ)
    p q p q (pullbackForm g q)) u v = B q (D q u) (D q v)
  rw [inCoordinates_apply_eq₂ hq hq
    (show q∈(trivializationAt ℝ (fun _ : A=>ℝ) p).baseSet from trivial)]
  unfold B
  rw [inCoordinates_apply_eq₂ ha ha
    (show val q∈(trivializationAt ℝ (fun _ : N=>ℝ) (val p)).baseSet from trivial)]
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,LinearMap.id_coe,id_eq]
  let T := t.continuousLinearEquivAt ℝ q hq
  let V := a.continuousLinearEquivAt ℝ (val q) ha
  have hDcoord (w : Euc3) : D q w=V (mfderiv I₀ I3 val q (T.symm w)) := by
    unfold D inTangentCoordinates
    change (ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I₀)
      Euc3 (TangentSpace I3) p q (val p) (val q) (mfderiv I₀ I3 val q)) w = _
    rw [ContinuousLinearMap.inCoordinates_eq hq ha]
    rfl
  have ht (w : Euc3) : t.symm q w=T.symm w := by
    rw [←Trivialization.symmL_apply (R:=ℝ) t hq,
      ←Trivialization.symm_continuousLinearEquivAt_eq' (R:=ℝ) t hq]
    rfl
  have ha' (w : Euc3) : a.symm (val q) w=V.symm w := by
    rw [←Trivialization.symmL_apply (R:=ℝ) a ha,
      ←Trivialization.symm_continuousLinearEquivAt_eq' (R:=ℝ) a ha]
    rfl
  change pullbackForm g q (t.symm q u) (t.symm q v) =
    g.form (val q) (a.symm (val q) (D q u)) (a.symm (val q) (D q v))
  rw [ht,ht,ha',ha',hDcoord,hDcoord,V.symm_apply_apply,V.symm_apply_apply]
  rfl

def metric (g : PseudoRiemannianMetric I3 N) : PseudoRiemannianMetric I₀ A where
  form := pullbackForm g
  smooth_form := pullbackForm_smooth g
  symmetric := fun q u v=>g.symmetric (val q) (mfderiv I₀ I3 val q u) (mfderiv I₀ I3 val q v)
  nondegenerate := by
    intro q u v h
    apply (val_deriv_bijective q).1
    apply g.eq_of_form_eq
    intro w
    obtain ⟨w',rfl⟩ := (val_deriv_bijective q).2 w
    exact congrArg (fun L : TangentSpace I₀ q →L[ℝ] ℝ=>L w') h

theorem metric_pair (g : PseudoRiemannianMetric I3 N) (q : A) (u v : TangentSpace I₀ q) :
    (metric g).form q u v =
      g.form (val q) (mfderiv I₀ I3 val q u) (mfderiv I₀ I3 val q v) := rfl

def cov (g : PseudoRiemannianMetric I3 N) :
    CovariantDerivative I₀ Euc3 (TangentSpace I₀ : A→Type _) :=
  (metric g).adjusted AtlasConnection.chosenFlat

theorem cov_compatible (g : PseudoRiemannianMetric I3 N) : (metric g).Compatible (cov g) :=
  (metric g).adjusted_compatible _

theorem cov_torsionFree (g : PseudoRiemannianMetric I3 N) : (cov g).torsion=0 :=
  (metric g).adjusted_torsion_free _ AtlasConnection.chosenFlat_torsion

def field (X : PseudoRiemannianMetric.TangentField I3 N) : PseudoRiemannianMetric.TangentField I₀ A :=
  VectorField.mpullback I₀ I3 val X

theorem field_push (X : PseudoRiemannianMetric.TangentField I3 N) (q : A) :
    mfderiv I₀ I3 val q (field X q)=X (val q) :=
  (val_deriv_invertible q).self_apply_inverse _

theorem field_smooth (X : PseudoRiemannianMetric.TangentField I3 N)
    (hX : ContMDiff I3 I3.tangent ∞ (T% X)) : ContMDiff I₀ (I₀).tangent ∞ (T% (field X)) :=
  hX.mpullback_vectorField val_smooth val_deriv_invertible (by simp)

theorem field_parallel (g : PseudoRiemannianMetric I3 N)
    (D : CovariantDerivative I3 Euc3 (TangentSpace I3 : N→Type _))
    (hg : g.Compatible D) (ht : D.torsion=0) (X : PseudoRiemannianMetric.TangentField I3 N)
    (hX : ContMDiff I3 I3.tangent ∞ (T% X)) (hpar : ∀ p u,D X p u=0)
    (q : A) (u : TangentSpace I₀ q) : cov g (field X) q u=0 := by
  apply (val_deriv_bijective q).1
  rw [map_zero]
  have h := (metric g).covariantDerivative_mpullback_of_metric_isometry g val rfl
    (metric_pair g) val_smooth (cov g) D (cov_compatible g) (cov_torsionFree g) hg ht
    q X ((hX (val q)).mdifferentiableAt (by simp)) u
  exact h.trans (hpar _ _)

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticInterior
