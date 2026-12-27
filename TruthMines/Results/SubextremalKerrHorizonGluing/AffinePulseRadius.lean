module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffinePulseSeed

/-!
# Backward optical transport on the full affine pulse interval

The positivity margin and the exact Raychaudhuri constraint are
uniform near the origin even when the incoming affine cut moves
through zero.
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

def affineTerminal (b : ℝ) := killingTime (unitKerrKappa b) (5/4)

include hb in
lemma affineTerminal_mem : affineTerminal b∈Ioo (affinePatch b c).lo (affinePatch b c).hi :=
  ⟨lt_trans (by norm_num [affinePatch,affinePulsePatch]) (Real.exp_pos _),Real.exp_lt_exp.mpr (by
    have hκ := unitKerrKappa_pos hb
    nlinarith)⟩

def affineRadius (x : Correction.State X s) : Vec4→Fin 2→ℝ :=
  backwardRadius (affinePatch b c) (affineTerminal b) (affineLapse b hb s c x)
    (affineAngular b hb s c R x 0) (affineAngular b hb s c R x 1)
    (affineAngular b hb s c R x 2) (fun _=>1)

theorem affineRadius_rep :
    VRep (affinePatch b c) (s+1) (affineRadius b hb s c R : Correction.State X s→Vec4→Fin 2→ℝ) :=
  backwardRadius_rep (affinePulseCoeff (X:=X) b hb s c R) (Rep.const 1)
    (affineTerminal_mem b hb c)

lemma affineRegular {k : ℕ} (hk : k≤s+3) :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      ContDiffOn ℝ (k:WithTop ℕ∞) (affineLapse b hb s c x) (cylH4 (affinePatch b c).lo (affinePatch b c).hi) ∧
      ∀ i,ContDiffOn ℝ (k:WithTop ℕ∞) (affineAngular b hb s c R x i)
        (cylH4 (affinePatch b c).lo (affinePatch b c).hi) := by
  have h := affinePulseCoeff (X:=X) b hb s c R
  filter_upwards [h.lapse.smoothFixed hk (affineLapse_proj b hb s c),
    h.xx.smoothFixed hk (fun x z=>affineAngular_proj b hb s c R x 0 z),
    h.xy.smoothFixed hk (fun x z=>affineAngular_proj b hb s c R x 1 z),
    h.yy.smoothFixed hk (fun x z=>affineAngular_proj b hb s c R x 2 z)] with x hΩ h0 h1 h2
  exact ⟨hΩ,fun i=>by fin_cases i <;> assumption⟩

lemma affinePositive :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      (∀ z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi,0<affineLapse b hb s c x z) ∧
      (∀ z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi,0<affineAngular b hb s c R x 0 z) ∧
      (∀ z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi,
        0<affineAngular b hb s c R x 0 z*affineAngular b hb s c R x 2 z-
          (affineAngular b hb s c R x 1 z)^2) := by
  have h := affinePulseCoeff (X:=X) b hb s c R
  filter_upwards [near_iff.mp h.pos.pos,near_iff.mp h.elliptic.pos,
    near_iff.mp h.det.pos] with x hΩ hx hd
  refine ⟨fun z hz=>?_,fun z hz=>?_,fun z hz=>?_⟩
  · simpa only [affineLapse_proj] using hΩ _ (Patch.project (P:=affinePatch b c) hz)
  · simpa only [affineAngular_proj] using hx _ (Patch.project (P:=affinePatch b c) hz)
  · simpa only [area,affineAngular_proj] using hd _ (Patch.project (P:=affinePatch b c) hz)

theorem affineRadius_solution :
    ∀ᶠ x : Correction.State X s in 𝓝 0,RadiusSolution (affinePatch b c).lo (affinePatch b c).hi
      (affineTerminal b) (s+2)
      (affineLapse b hb s c x) (affineAngular b hb s c R x 0)
      (affineAngular b hb s c R x 1) (affineAngular b hb s c R x 2) (fun _=>1)
      (affineRadius b hb s c R x) := by
  filter_upwards [affineRegular (X:=X) b hb s c R (k:=s+3) le_rfl,
    affinePositive (X:=X) b hb s c R] with x hr hp
  exact backwardRadius_spec (P:=affinePatch b c) (r:=s+2) (by omega)
    (affineTerminal_mem b hb c) hr.1 (hr.2 0) (hr.2 1) (hr.2 2) contDiffOn_const
    hp.1 hp.2.2

lemma affineAngular_base_deriv (i : Fin 3) (z : Vec4) :
    pderiv4 1 (affineAngular b hb s c R (0:Correction.State X s) i) z=0 := by
  rw [show affineAngular b hb s c R (0:Correction.State X s) i =
      liftPt2_4 (referenceComponent b i) from funext (affineAngular_zero b hb s c R i)]
  rw [pderiv4_one_liftPt2_4]

theorem affineRadius_zero {z : Vec4} (hz : z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi) :
    affineRadius b hb s c R (0:Correction.State X s) z=![1,0] := by
  have h := (affineRadius_solution (X:=X) b hb s c R).self_of_nhds
  have hr := (affineRegular (X:=X) b hb s c R (k:=1) (by omega)).self_of_nhds
  have hp := (affinePositive (X:=X) b hb s c R).self_of_nhds
  have hA := (radiusMatrix_reg (r:=0) hr.1 (hr.2 0) (hr.2 1) (hr.2 2) hp.1 hp.2.2).continuousOn
  apply h.stationary (by omega) (affineTerminal_mem b hb c)
    Subset.rfl hA ?_ 1 (fun _ _ _ _=>rfl) hz
  intro w hw hw0
  simp [shearCoefficient,sphereMetricVShearSq4,affineAngular_base_deriv]

theorem affineRadius_lower :
    Lower (affinePatch b c) (fun (x : Correction.State X s) z=>affineRadius b hb s c R x z 0) := by
  apply ((affineRadius_rep (X:=X) b hb s c R) 0).lower_of_base
    (affinePatch_order b c) (d:=1/2) (by norm_num)
  intro z hz
  rw [affineRadius_zero b hb s c R hz.1]
  norm_num

def affineMetric (x : Correction.State X s) (i : Fin 3) (z : Vec4) :=
  (affineRadius b hb s c R x z 0)^2*affineAngular b hb s c R x i z

lemma affineMetric_rep (i : Fin 3) :
    Rep (affinePatch b c) (s+1) (fun x=>affineMetric b hb s c R x i) :=
  ((affineRadius_rep (X:=X) b hb s c R) 0).squared.mul (affineAngular_rep b hb s c R i)

theorem affineMetric_seed :
    Seed (affinePatch b c) (s+1)
      (affineLapse b hb s c : Correction.State X s→Vec4→ℝ)
      (fun x=>affineMetric b hb s c R x 0)
      (fun x=>affineMetric b hb s c R x 1)
      (fun x=>affineMetric b hb s c R x 2) := by
  have hr := affineRadius_lower (X:=X) b hb s c R
  have h := affineAngular_seed (X:=X) b hb s c R
  refine ⟨h.lapse,Order.of_rep (affineMetric_rep b hb s c R 0) le_rfl (by omega),
    Order.of_rep (affineMetric_rep b hb s c R 1) le_rfl (by omega),
    Order.of_rep (affineMetric_rep b hb s c R 2) le_rfl (by omega),h.pos,hr.sq.mul h.elliptic,?_⟩
  apply ((hr.sq.sq).mul h.det).congr
  exact Eventually.of_forall fun q=>by simp only [area,affineMetric]; ring

theorem affineMetric_ray :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      ∀ z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi,z 0=0 →
      ricci4 (jetDoubleNullMetric4 (stage0JetData4 (affineLapse b hb s c x)
        (affineMetric b hb s c R x 0) (affineMetric b hb s c R x 1)
        (affineMetric b hb s c R x 2))) z 1 1=0 := by
  filter_upwards [affineRadius_solution (X:=X) b hb s c R,
    near_iff.mp (affineRadius_lower (X:=X) b hb s c R).pos,
    affineRegular (X:=X) b hb s c R (k:=2) (by omega),
    affinePositive (X:=X) b hb s c R,affineAngular_det_deriv (X:=X) b hb s c R]
      with x hy hY hr hp hdv
  have hpY (z : Vec4) (hz : z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi) :
      0<affineRadius b hb s c R x z 0 := by
    rw [← hy.projected z]
    exact hY _ (Patch.project (P:=affinePatch b c) hz)
  intro z hz hz0
  exact hy.ray (by omega) hr.1 (hr.2 0) (hr.2 1) (hr.2 2) hp.1 hpY hp.2.1 hp.2.2
    (fun w hw _=>hdv w hw) hz hz0

lemma affineMetric_proj :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ i z,affineMetric b hb s c R x i (projH4 z)=
      affineMetric b hb s c R x i z := by
  filter_upwards [affineRadius_solution (X:=X) b hb s c R] with x h i z
  rw [affineMetric,affineMetric,h.projected,affineAngular_proj]

end TruthMines.SubextremalKerrHorizonGluing.Correction
