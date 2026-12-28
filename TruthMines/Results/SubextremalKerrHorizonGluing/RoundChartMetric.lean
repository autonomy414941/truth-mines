module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrAngularCovariance

/-!
# The round metric and the inverse angular pullback in stereographic coordinates
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness Correction

def roundMetric (p : Pt2) : Fin 3→ℝ :=
  roundAreaWeight2 p•(![1,0,1]:Fin 3→ℝ)

lemma roundMetric_pull {p : Pt2} (hp : normSq2 p≠0) :
    pullAngular p (roundMetric (stereoTransition2 p))=roundMetric p := by
  obtain ⟨h₁,h₂⟩ := stereoJac2D_orthog hp
  change roundAreaWeight2 (stereoTransition2 p)*(1/(normSq2 p)^2)=roundAreaWeight2 p at h₂
  unfold roundMetric
  rw [pullAngular_smul]
  funext i
  fin_cases i
  · simpa [pullAngular,Pi.smul_apply,smul_eq_mul,← h₁] using h₂
  · simp [pullAngular,Pi.smul_apply,smul_eq_mul]
  · simpa [pullAngular,Pi.smul_apply,smul_eq_mul,← h₁,add_comm] using h₂

lemma roundMetric_det (p : Pt2) :
    angularDet (roundMetric p)=(roundAreaWeight2 p)^2 := by
  simp [roundMetric,angularDet,Pi.smul_apply,smul_eq_mul]
  ring

lemma pullAngular_inverse {p : Pt2} (hp : normSq2 p≠0) (v : Fin 3→ℝ) :
    pullAngular p (pullAngular (stereoTransition2 p) v)=v := by
  have hs : normSq2 (stereoTransition2 p)≠0 := by
    rw [normSq2_stereoTransition2 hp]; positivity
  have h₁ : stereoJac2D11 (stereoTransition2 p)=p.2^2-p.1^2 := by
    unfold stereoJac2D11
    rw [normSq2_stereoTransition2 hp]
    unfold stereoTransition2
    dsimp only
    field_simp [hp]
  have h₂ : stereoJac2D12 (stereoTransition2 p)= -2*p.1*p.2 := by
    unfold stereoJac2D12
    rw [normSq2_stereoTransition2 hp]
    unfold stereoTransition2
    dsimp only
    field_simp [hp]
  funext i
  fin_cases i <;> simp [pullAngular,h₁,h₂] <;>
    unfold stereoJac2D11 stereoJac2D12 <;> field_simp [hp] <;> unfold normSq2 <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
