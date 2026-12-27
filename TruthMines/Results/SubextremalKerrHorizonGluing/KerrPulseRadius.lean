module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseBounds
public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalFirstVariation

/-!
# Actual backward optical family for the three nonlinear Kerr pulses

The determinant-normalized metric and prescribed lapse are those of
the true Kerr response directions. Solve the radius and expansion
backwards from the prescribed terminal cut, with full Sobolev smooth
dependence and uniform positivity. No potential is divided by the
non-expanding terminal expansion.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X →L[ℝ] Potentials (s+8))

@[simp] lemma pulseLapse_proj (x : Correction.State X s) (z : Vec4) :
    pulseLapse b hb s c x (projH4 z)=pulseLapse b hb s c x z := by
  simp [pulseLapse,angle]

@[simp] lemma rawAngular_proj (x : Correction.State X s) (i : Fin 3) (z : Vec4) :
    rawAngular b hb s c R x i (projH4 z)=rawAngular b hb s c R x i z := by
  simp [rawAngular,angle]

@[simp] lemma pulseAngular_proj (x : Correction.State X s) (i : Fin 3) (z : Vec4) :
    pulseAngular b hb s c R x i (projH4 z)=pulseAngular b hb s c R x i z := by
  simp [pulseAngular,referenceDet,angle]

def pulseRadius (x : Correction.State X s) : Vec4→Fin 2→ℝ :=
  backwardRadius (Collar.center c) (5/4) (pulseLapse b hb s c x)
    (pulseAngular b hb s c R x 0) (pulseAngular b hb s c R x 1)
    (pulseAngular b hb s c R x 2) (fun _=>1)

theorem pulseCoeff :
    Coeff (Collar.center c) (s+1)
      (pulseLapse b hb s c : Correction.State X s→Vec4→ℝ)
      (fun x=>pulseAngular b hb s c R x 0)
      (fun x=>pulseAngular b hb s c R x 1)
      (fun x=>pulseAngular b hb s c R x 2) := by
  simpa only [pulseLapse_proj,pulseAngular_proj] using
    (pulseAngular_seed (X:=X) b hb s c R).projected

theorem pulseRadius_rep :
    VRep (Collar.center c) (s+1) (pulseRadius b hb s c R : Correction.State X s→Vec4→Fin 2→ℝ) :=
  backwardRadius_rep (pulseCoeff (X:=X) b hb s c R) (Rep.const 1)
    (by norm_num [Collar.center])

private lemma pulseRegular {k : ℕ} (hk : k≤s+3) :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      ContDiffOn ℝ (k:WithTop ℕ∞) (pulseLapse b hb s c x) (cylH4 (1/2) (3/2)) ∧
      ∀ i,ContDiffOn ℝ (k:WithTop ℕ∞) (pulseAngular b hb s c R x i)
        (cylH4 (1/2) (3/2)) := by
  have h := pulseCoeff (X:=X) b hb s c R
  filter_upwards [h.lapse.smooth (k:=k) (by omega),h.xx.smooth (k:=k) (by omega),
    h.xy.smooth (k:=k) (by omega),h.yy.smooth (k:=k) (by omega)] with x hΩ h₁ h₂ h₃
  refine ⟨?_,fun i=>?_⟩
  · simpa only [pulseLapse_proj,Collar.center] using hΩ
  · fin_cases i
    · change ContDiffOn ℝ (k:WithTop ℕ∞) (pulseAngular b hb s c R x 0) _
      simpa only [pulseAngular_proj,Collar.center] using h₁
    · change ContDiffOn ℝ (k:WithTop ℕ∞) (pulseAngular b hb s c R x 1) _
      simpa only [pulseAngular_proj,Collar.center] using h₂
    · change ContDiffOn ℝ (k:WithTop ℕ∞) (pulseAngular b hb s c R x 2) _
      simpa only [pulseAngular_proj,Collar.center] using h₃

private lemma pulsePositive :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      (∀ z∈cylH4 (1/2) (3/2),0<pulseLapse b hb s c x z) ∧
      (∀ z∈cylH4 (1/2) (3/2),0<pulseAngular b hb s c R x 0 z) ∧
      (∀ z∈cylH4 (1/2) (3/2),
        0<pulseAngular b hb s c R x 0 z*pulseAngular b hb s c R x 2 z-
          (pulseAngular b hb s c R x 1 z)^2) := by
  have h := pulseCoeff (X:=X) b hb s c R
  filter_upwards [near_iff.mp h.pos.pos,near_iff.mp h.elliptic.pos,
    near_iff.mp h.det.pos] with x hΩ hx hd
  refine ⟨fun z hz=>?_,fun z hz=>?_,fun z hz=>?_⟩
  · simpa only [pulseLapse_proj] using hΩ _ (Patch.project (P:=Collar.center c) hz)
  · simpa only [pulseAngular_proj] using hx _ (Patch.project (P:=Collar.center c) hz)
  · simpa only [area,pulseAngular_proj] using hd _ (Patch.project (P:=Collar.center c) hz)

theorem pulseRadius_solution :
    ∀ᶠ x : Correction.State X s in 𝓝 0,RadiusSolution (1/2) (3/2) (5/4) (s+2)
      (pulseLapse b hb s c x) (pulseAngular b hb s c R x 0)
      (pulseAngular b hb s c R x 1) (pulseAngular b hb s c R x 2) (fun _=>1)
      (pulseRadius b hb s c R x) := by
  filter_upwards [pulseRegular (X:=X) b hb s c R (k:=s+3) le_rfl,
    pulsePositive (X:=X) b hb s c R] with x hr hp
  exact backwardRadius_spec (P:=Collar.center c) (r:=s+2) (by omega)
    (by norm_num [Collar.center]) hr.1 (hr.2 0) (hr.2 1) (hr.2 2) contDiffOn_const
    hp.1 hp.2.2

lemma pulseAngular_base_deriv (i : Fin 3) (z : Vec4) :
    pderiv4 1 (pulseAngular b hb s c R (0:Correction.State X s) i) z=0 := by
  rw [show pulseAngular b hb s c R (0:Correction.State X s) i =
      liftPt2_4 (referenceComponent b i) from funext (pulseAngular_zero b hb s c R i)]
  rw [pderiv4_one_liftPt2_4]

theorem pulseRadius_zero {z : Vec4} (hz : z∈cylH4 (1/2) (3/2)) :
    pulseRadius b hb s c R (0:Correction.State X s) z=![1,0] := by
  have h := (pulseRadius_solution (X:=X) b hb s c R).self_of_nhds
  have hr := (pulseRegular (X:=X) b hb s c R (k:=1) (by omega)).self_of_nhds
  have hp := (pulsePositive (X:=X) b hb s c R).self_of_nhds
  have hA := (radiusMatrix_reg (r:=0) hr.1 (hr.2 0) (hr.2 1) (hr.2 2) hp.1 hp.2.2).continuousOn
  apply h.stationary (by omega) (by norm_num : (5/4:ℝ)∈Ioo (1/2) (3/2))
    Subset.rfl hA ?_ 1 (fun _ _ _ _=>rfl) hz
  intro w hw hw0
  simp [shearCoefficient,sphereMetricVShearSq4,pulseAngular_base_deriv]

theorem pulseRadius_lower :
    Lower (Collar.center c) (fun (x : Correction.State X s) z=>pulseRadius b hb s c R x z 0) := by
  apply ((pulseRadius_rep (X:=X) b hb s c R) 0).lower_of_base
    (by norm_num [Collar.center]) (d:=1/2) (by norm_num)
  intro z hz
  rw [pulseRadius_zero b hb s c R hz.1]
  norm_num

end TruthMines.SubextremalKerrHorizonGluing.Correction
