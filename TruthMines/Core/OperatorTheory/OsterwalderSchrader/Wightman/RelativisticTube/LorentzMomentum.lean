module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.NativeIdentification

/-! The Euclidean dual of the true Lorentz momentum cone and the
actual Fourier-coordinate action of all proper orthochronous
Lorentz transformations. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function MeasureTheory FourierTransform
open scoped Topology BigOperators ContDiff SchwartzMap FourierTransform InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

theorem forwardCone_time_norm {p : Euclidean4} :
    p∈forwardCone ↔ ‖spatialPart p‖≤p 0 := by
  constructor
  · intro hp
    have h := hp.2
    rw [minkowskiSq_time_space] at h
    nlinarith [hp.1,norm_nonneg (spatialPart p)]
  · intro hp
    refine ⟨(norm_nonneg _).trans hp,?_⟩
    rw [minkowskiSq_time_space]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0≤p 0+‖spatialPart p‖ by linarith [norm_nonneg (spatialPart p)])]

/-- The physical forward cone is exactly its Euclidean dual. -/
theorem forwardCone_self_dual (p : Euclidean4) :
    p∈forwardCone ↔ ∀ q∈forwardCone,0≤ inner ℝ p q := by
  constructor
  · intro hp q hq
    rw [forwardCone_time_norm] at hp hq
    rw [spatial_inner_split]
    have h := neg_le_of_abs_le (abs_real_inner_le_norm (spatialPart p) (spatialPart q))
    have hmul := mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp)
    linarith
  · intro hp
    have h₀ := hp (spacetimePoint 1 0) (forwardCone_time_norm.mpr (by simp))
    rw [spatial_inner_split] at h₀
    have hp₀ : 0≤p 0 := by simpa using h₀
    by_contra! hn
    have hs := not_le.mp (forwardCone_time_norm.not.mp hn)
    let z := spatialPart p
    have hz : 0<‖z‖ := by dsimp [z]; linarith
    let q := spacetimePoint ‖z‖ (-z)
    have hq : q∈forwardCone := forwardCone_time_norm.mpr (by simp [q])
    have h := hp q hq
    rw [spatial_inner_split] at h
    simp only [q,spacetimePoint_time,spatialPart_point,inner_neg_right,real_inner_self_eq_norm_sq] at h
    have hh := mul_pos (sub_pos.mpr (show p 0<‖z‖ from hs)) hz
    change 0≤p 0*‖z‖+ - inner ℝ z z at h
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith

theorem lorentz_adjoint_forward (L : Lorentz) {p : Euclidean4} (hp : p∈forwardCone) :
    L.linear.toContinuousLinearMap.adjoint p∈forwardCone := by
  apply (forwardCone_self_dual _).2
  intro q hq
  rw [L.linear.toContinuousLinearMap.adjoint_inner_left]
  exact (forwardCone_self_dual p).1 hp _ ((L.future q).2 hq)

theorem openForwardCone_iff {p : Euclidean4} :
    p∈openForwardCone ↔ p∈forwardCone ∧ 0<minkowskiSq p := by
  rw [forwardCone_time_norm,minkowskiSq_time_space]
  change ‖spatialPart p‖<p 0 ↔ ‖spatialPart p‖≤p 0 ∧ 0<p 0^2-‖spatialPart p‖^2
  constructor
  · intro h
    have hp : 0<p 0+‖spatialPart p‖ := by linarith [norm_nonneg (spatialPart p)]
    have hprod := mul_pos (sub_pos.mpr h) hp
    exact ⟨h.le,by nlinarith only [hprod]⟩
  · rintro ⟨h,h'⟩
    by_contra! hn
    have he := le_antisymm h hn
    rw [he,sub_self] at h'
    exact (lt_irrefl _ h')

theorem lorentz_openForward (L : Lorentz) {p : Euclidean4} (hp : p∈openForwardCone) :
    L.linear p∈openForwardCone := by
  obtain ⟨h₁,h₂⟩ := openForwardCone_iff.mp hp
  exact openForwardCone_iff.mpr ⟨(L.future p).2 h₁, by rwa [L.metric]⟩

theorem lorentz_real_measurePreserving (L : Lorentz) :
    MeasurePreserving L.linear volume volume := by
  refine ⟨L.linear.continuous.measurable,?_⟩
  change Measure.map (L.linear.toLinearMap : Euclidean4→Euclidean4) volume=volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [L.proper]; exact one_ne_zero),
    L.proper,inv_one,abs_one,ENNReal.ofReal_one,one_smul]

/-- The genuine componentwise Lorentz transformation in the flattened
absolute coordinate space. -/
def flatLorentz (L : Lorentz) (n : ℕ) : Flat n≃L[ℝ]Flat n :=
  (flat n).symm.trans ((ContinuousLinearEquiv.piCongrRight fun _ : Fin n=>L.linear).trans (flat n))

@[simp] theorem flatLorentz_apply (L : Lorentz) (n : ℕ) (p : Flat n) :
    flatLorentz L n p=flat n (fun i=>L.linear ((flat n).symm p i)) := rfl

theorem flatLorentz_symm_apply (L : Lorentz) (n : ℕ) (p : Flat n) :
    (flatLorentz L n).symm p=flat n (fun i=>L.linear.symm ((flat n).symm p i)) := rfl

theorem flatLorentz_measurePreserving (L : Lorentz) (n : ℕ) :
    MeasurePreserving (flatLorentz L n) volume volume :=
  (flat_measurePreserving n).comp ((volume_preserving_pi fun _ : Fin n=>lorentz_real_measurePreserving L).comp
    (MeasurePreserving.symm ((flat n).toHomeomorph.toMeasurableEquiv) (flat_measurePreserving n)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The adjoint of a genuine continuous linear equivalence, with
inverse the adjoint of its inverse. -/
def adjointEquiv (R : E≃L[ℝ]E) : E≃L[ℝ]E where
  toLinearEquiv :=
    { toLinearMap := R.toContinuousLinearMap.adjoint.toLinearMap
      invFun := R.symm.toContinuousLinearMap.adjoint
      left_inv := by
        intro p
        apply ext_inner_right ℝ
        intro x
        change inner ℝ (R.symm.toContinuousLinearMap.adjoint (R.toContinuousLinearMap.adjoint p)) x=inner ℝ p x
        rw [R.symm.toContinuousLinearMap.adjoint_inner_left]
        change inner ℝ (R.toContinuousLinearMap.adjoint p) (R.symm x)=inner ℝ p x
        rw [R.toContinuousLinearMap.adjoint_inner_left]
        simp
      right_inv := by
        intro p
        apply ext_inner_right ℝ
        intro x
        change inner ℝ (R.toContinuousLinearMap.adjoint (R.symm.toContinuousLinearMap.adjoint p)) x=inner ℝ p x
        rw [R.toContinuousLinearMap.adjoint_inner_left]
        change inner ℝ (R.symm.toContinuousLinearMap.adjoint p) (R x)=inner ℝ p x
        rw [R.symm.toContinuousLinearMap.adjoint_inner_left]
        simp }
  continuous_toFun := R.toContinuousLinearMap.adjoint.continuous
  continuous_invFun := R.symm.toContinuousLinearMap.adjoint.continuous

@[simp] theorem adjointEquiv_apply (R : E≃L[ℝ]E) (p : E) :
    adjointEquiv R p=R.toContinuousLinearMap.adjoint p := rfl

theorem flatLorentz_adjoint_blocks (L : Lorentz) (n : ℕ) (p : Flat n) :
    adjointEquiv (flatLorentz L n) p=
      flat n (fun i=>L.linear.toContinuousLinearMap.adjoint ((flat n).symm p i)) := by
  apply ext_inner_right ℝ
  intro x
  calc
    _ = inner ℝ p (flatLorentz L n x) := (flatLorentz L n).toContinuousLinearMap.adjoint_inner_left x p
    _ = ∑ i,inner ℝ ((flat n).symm p i) (L.linear ((flat n).symm x i)) := by
      rw [flatLorentz_apply,← (flat n).apply_symm_apply p,flat_inner_sum]
      simp
    _ = _ := by
      rw [← (flat n).apply_symm_apply x,flat_inner_sum]
      simp only [ContinuousLinearEquiv.symm_apply_apply,L.linear.toContinuousLinearMap.adjoint_inner_left]
      rfl

theorem flatLorentz_adjoint_suffix (L : Lorentz) (n m : ℕ) (p : Flat n) :
    suffixMomentumAfter n m (adjointEquiv (flatLorentz L n) p)=
      L.linear.toContinuousLinearMap.adjoint (suffixMomentumAfter n m p) := by
  rw [flatLorentz_adjoint_blocks,suffixMomentumAfter,suffixMomentumAfter,map_sum]
  simp

theorem flatLorentz_adjoint_constraints (L : Lorentz) (k : ℕ) (i : Option (Fin k))
    {p : Flat (k+1)} (hp : p∈momentumConstraint k i) :
    adjointEquiv (flatLorentz L (k+1)) p∈momentumConstraint k i := by
  cases i with
  | none =>
    change totalMomentum (k+1) p=0 at hp
    change totalMomentum (k+1) (adjointEquiv (flatLorentz L (k+1)) p)=0
    rw [totalMomentum_eq_sum,flatLorentz_adjoint_suffix,←totalMomentum_eq_sum,hp,map_zero]
  | some j =>
    change suffixMomentumAfter (k+1) (j.val+1) p∈forwardCone at hp
    change suffixMomentumAfter (k+1) (j.val+1) (adjointEquiv (flatLorentz L (k+1)) p)∈forwardCone
    rw [flatLorentz_adjoint_suffix]
    exact lorentz_adjoint_forward L hp

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
