module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealTrace
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.DistributionGluing

/-! # Primitive permutation symmetry on the original off-diagonal domain

No symmetry of an arbitrary ambient contact extension is asserted.
On the intersection of two strictly chronological real chambers the
two actual continuous densities agree, by exact distributional
covariance, measure-preserving pullback and uniqueness of density.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality

theorem collisionFlat_permutation {n : ℕ} {f : Test n}
    (hf : CollisionFlat f) (p : Equiv.Perm (Fin n)) :
    CollisionFlat (permutationTest n p f) := by
  intro x hx
  let A : Tuples n →L[ℝ] Tuples n :=
    ContinuousLinearMap.pi fun i=>ContinuousLinearMap.proj (p.symm i)
  obtain ⟨i,j,hij,he⟩ := hx
  have hy : ∃ i j : Fin n, i≠j ∧ (A x) i=(A x) j :=
    ⟨p i,p j,p.injective.ne hij,by change x (p.symm (p i))=x (p.symm (p j)); simpa⟩
  obtain ⟨h0,hd⟩ := hf (A x) hy
  have e : (permutationTest n p f : Tuples n→ℂ)=(f : Tuples n→ℂ) ∘ A := by
    funext y
    rw [permutationTest_apply]
    rfl
  rw [e]
  refine ⟨h0,fun r=>?_⟩
  rw [A.iteratedFDeriv_comp_right (f := (f : Tuples n→ℂ)) f.smooth' x (i:=r) (by simp),hd]
  ext v
  simp

/-- Corrected scalar Euclidean axiom E3 on the primitive collision-flat
Schwartz subspace. It is independent of the extensions used for E0'. -/
def FlatPermutationSymmetry (S : FlatScalarFamily) : Prop :=
  ∀ n (f : collisionFlatSpace n) (p : Equiv.Perm (Fin n)),
    S n f=S n ⟨permutationTest n p f.val,collisionFlat_permutation f.property p⟩

private theorem primitive_ordered_density_eq {S : FlatScalarFamily} {F : ScalarFamily}
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {k : ℕ} (A : Tuples (k+1) ≃L[ℝ] Tuples (k+1)) (hA : MeasurePreserving A)
    (hInv : ∀ f g : collisionFlatSpace (k+1),
      (∀ x,g.val x=f.val (A x)) → S (k+1) f=S (k+1) g)
    (X : Tuples (k+1)) (hX : strictChronological X) (hAX : strictChronological (A X)) :
    actualRealSchwinger h (relativeTimes X) (spaceGaps X)=
      actualRealSchwinger h (relativeTimes (A X)) (spaceGaps (A X)) := by
  let Q := canonicalAbsoluteCoords (k+1)
  let D := correctedPhysicalDensity h (k+1)
  let O : Set (Eucl ((k+1)*4)) :=
    (Q.symm ⁻¹' {x | strictChronological x}) ∩ ((A ∘ Q.symm) ⁻¹' {x | strictChronological x})
  have hO : IsOpen O := ((strictChronological_open _).preimage Q.symm.continuous).inter
    ((strictChronological_open _).preimage (A.continuous.comp Q.symm.continuous))
  have hQ : MeasurePreserving Q := canonicalCoords_measurePreserving _
  have hD (x : Tuples (k+1)) (hx : strictChronological x) : ContinuousAt D x :=
    correctedPhysicalDensity_continuousAt h hx
  have h₁ : ContinuousOn (D ∘ Q.symm) O := fun x hx=>
    ((hD _ hx.1).comp Q.symm.continuous.continuousAt).continuousWithinAt
  have h₂ : ContinuousOn (D ∘ A ∘ Q.symm) O := fun x hx=>
    ((hD _ hx.2).comp (A.continuous.comp Q.symm.continuous).continuousAt).continuousWithinAt
  have H := continuous_representatives_eqOn hO h₁ h₂ (fun φ hc hs=>by
    let f : Test (k+1) := affinePull Q 0 φ
    let g : Test (k+1) := affinePull A.symm 0 f
    have hf (x : Tuples (k+1)) : f x=φ (Q x) := by simp [f]
    have hg (x : Tuples (k+1)) : g (A x)=f x := by simp [g]
    have hsf : tsupport (f : Tuples (k+1)→ℂ)⊆{x | strictChronological x} := by
      rw [show f=affinePull Q 0 φ from rfl,affinePull_tsupport]
      intro x hx
      have he : Q x∈tsupport (φ : Eucl ((k+1)*4)→ℂ) := by simpa using hx
      have hh := (hs he).1
      change strictChronological (Q.symm (Q x)) at hh
      simpa using hh
    have hsg : tsupport (g : Tuples (k+1)→ℂ)⊆{x | strictChronological x} := by
      rw [show g=affinePull A.symm 0 f from rfl,affinePull_tsupport]
      intro x hx
      have he : A.symm x∈tsupport (f : Tuples (k+1)→ℂ) := by simpa using hx
      have hh : Q (A.symm x)∈tsupport (φ : Eucl ((k+1)*4)→ℂ) := by
        rw [show f=affinePull Q 0 φ from rfl,affinePull_tsupport] at he
        simpa using he
      have h := (hs hh).2
      change strictChronological (A (Q.symm (Q (A.symm x)))) at h
      simpa using h
    have hfc := chronologicalFlat_of_tsupport f hsf
    have hgc := chronologicalFlat_of_tsupport g hsg
    have hEq : (∫ x : Tuples (k+1),D x*f x)=∫ x : Tuples (k+1),D x*g x := by
      simp_rw [D,physicalDensity_eq_real_schwinger]
      rw [←(hR.trace k f hfc).2,←(hR.trace k g hgc).2]
      exact (hInv ⟨g,hgc.collisionFlat⟩ ⟨f,hfc.collisionFlat⟩ (fun x=>(hg x).symm)).symm
    calc
      _ = ∫ x : Tuples (k+1),D x*f x := by
        rw [←hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
        apply integral_congr_ae
        filter_upwards with x
        simp [hf]
      _ = ∫ x : Tuples (k+1),D x*g x := hEq
      _ = ∫ x : Tuples (k+1),D (A x)*f x := by
        rw [←hA.integral_comp A.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
        apply integral_congr_ae
        filter_upwards with x
        rw [hg]
      _ = _ := by
        rw [←hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
        apply integral_congr_ae
        filter_upwards with x
        simp [hf])
  have hx : Q X∈O := by
    change strictChronological (Q.symm (Q X)) ∧ strictChronological (A (Q.symm (Q X)))
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using And.intro hX hAX
  have hEq := H hx
  change D (Q.symm (Q X))=D (A (Q.symm (Q X))) at hEq
  simpa only [ContinuousLinearEquiv.symm_apply_apply,D,physicalDensity_eq_real_schwinger] using hEq

/-- The literal proper Euclidean motion and permutation invariance of
the original chronological density, whenever both endpoint tuples are
in strict chronological chambers. -/
theorem primitive_ordered_rotation_permutation {S : FlatScalarFamily} {F : ScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {k : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (hd : LinearMap.det R.toLinearEquiv.toLinearMap=1) (p : Equiv.Perm (Fin (k+1)))
    (X : Tuples (k+1)) (hX : strictChronological X)
    (hY : strictChronological (fun i=>R (X (p.symm i)))) :
    actualRealSchwinger h (relativeTimes X) (spaceGaps X)=
      actualRealSchwinger h (relativeTimes (fun i=>R (X (p.symm i))))
        (spaceGaps (fun i=>R (X (p.symm i)))) := by
  let P := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (k+1)=>Euclidean4) p
  let L := ContinuousLinearEquiv.piCongrRight (fun _ : Fin (k+1)=>R.toContinuousLinearEquiv)
  let A := P.trans L
  have hP : MeasurePreserving P :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (k+1)=>Euclidean4) p
  have hL : MeasurePreserving L := volume_preserving_pi (fun _ : Fin (k+1)=>R.measurePreserving)
  have hA : MeasurePreserving A := hL.comp hP
  have hAx (x : Tuples (k+1)) : A x=(fun i=>R (x (p.symm i))) := by
    funext i
    simp [A,P,L,ContinuousLinearEquiv.piCongrLeft,Equiv.piCongrLeft]
  rw [←hAx X]
  apply primitive_ordered_density_eq hR A hA _ X hX
  · rw [hAx]; exact hY
  · intro f g he
    let q : collisionFlatSpace (k+1) := ⟨rotateTest _ R f.val,collisionFlat_rotation f.property R⟩
    have hEq : g=⟨permutationTest _ p q.val,collisionFlat_permutation q.property p⟩ := by
      apply Subtype.ext
      ext x
      rw [he x,hAx,permutationTest_apply]
      simp only [q,rotateTest_apply]
    rw [hEq,←hE3 _ q p]
    exact hS.rotations _ f R hd

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
