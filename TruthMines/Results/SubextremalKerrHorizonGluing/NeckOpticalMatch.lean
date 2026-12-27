module
public import TruthMines.Results.SubextremalKerrHorizonGluing.FullShiftMatches
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineNeckOptics

/-! Exact four-coefficient optical matching of the sacrificial tail with the affine Kerr ray. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)

theorem near_affine_cut (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) :
    ∀ᶠ x in 𝓝 0, |a x|<min 1 (affineClipBase (unitKerrKappa b))/(2*Real.exp (unitKerrKappa b)) := by
  have hp : 0<min 1 (affineClipBase (unitKerrKappa b))/(2*Real.exp (unitKerrKappa b)) :=
    div_pos (lt_min zero_lt_one (Real.exp_pos _)) (mul_pos (by norm_num) (Real.exp_pos _))
  have ht : Tendsto a (𝓝 0) (𝓝 0) := ha0 ▸ ha.continuous.continuousAt
  have he : ∀ᶠ y : ℝ in 𝓝 0,y∈Metric.ball 0 (min 1 (affineClipBase (unitKerrKappa b))/(2*Real.exp (unitKerrKappa b))) := Metric.ball_mem_nhds _ hp
  exact ht.eventually (he.mono fun y hy=>by simpa [Metric.mem_ball,Real.dist_eq] using hy)

theorem neck_optical_same (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) :
    ∀ᶠ x in 𝓝 0,∀ c,∀ z∈cylH4 (39/2) 21,
      (D.assembled C c).Ω x z=sacLapse (unitKerrKappa b) z ∧
      (∀ i,(D.assembled C c).G i x z=
        (affineOptical b hb s R c).G i x (generatorChange (neckV (unitKerrKappa b) (a x)) z)) ∧
      (affineOptical b hb s R c).Ω x (generatorChange (neckV (unitKerrKappa b) (a x)) z)
        =1/Real.sqrt (unitKerrKappa b) := by
  filter_upwards [eventually_all.mpr (fun c=>neckRadius_matches b hb s R ha ha0 E.fixedTail E.support c),
    near_affine_cut (b:=b) ha ha0] with x hRad ha' c z hz
  let κ:=unitKerrKappa b
  let f:=neckV κ (a x)
  let w:=generatorChange f z
  have hκ : 0<κ := unitKerrKappa_pos hb
  have hbnd := neckV_bound hκ ha' hz.1.2
  have hz' : projH4 z∈cylH4 (39/2) 21 := projH4_mem_cylH4.mpr hz
  have hP : (D.assembled C c).SameAt (D.rightOptical c) x z :=
    OpticalFields.paste_same_right (by linarith [D.δRpos]) (by linarith [hz.1.1,D.δRsmall])
  have hS : (D.rightOptical c).SameAt (OpticalFields.ofRay (E.tail c)) x z := D.right_tail c x (by linarith [hz.1.1])
  have hT := hP.trans hS
  have hq (i : Fin 3) : sacAngular E.pack b c E.ε i (projH4 z)=referenceComponent b i (angle z) := by
    rw [sacAngular_quiet (pack:=E.pack) (b:=b) c E.ε i]
    · simp [angle]
    · intro j
      rcases E.support j with hj|hj <;> rw [hj,projH4_one] <;>
        exact lt_of_lt_of_le (by linarith [hz.1.1]) (le_abs_self _)
  have hA (i : Fin 3) : affineAngular b hb s c R x i (projH4 w)=referenceComponent b i (angle z) := by
    rw [affineAngular_quiet b hb s R c x i (by simpa [w,f,κ,generatorChange] using hbnd.2.le)]
    simp [w,f,angle]
  have hR : Polarization.fixedTail E.pack b κ c (affineTailR b hb s R a c) (affineTailP b hb s R a c) E.ε x (projH4 z) 0=
      affineRadius b hb s c R x (projH4 w) 0 := by
    have he := congrFun (hRad c (projH4 z) hz') 0
    simpa [neckRadius,w,f,κ,generatorChange_proj] using he
  refine ⟨hT.1,fun i=>?_,?_⟩
  · have hG := congrFun hT.2 i
    change (D.assembled C c).G i x z=(OpticalFields.ofRay (E.tail c)).G i x z at hG
    rw [hG]
    change (projectedTailRadius E.pack b κ E.ε (affineTailR b hb s R a) (affineTailP b hb s R a) c x z)^2*
      roundTailShape E.pack b E.ε c i z=affineMetric b hb s c R x i (projH4 w)
    rw [show roundTailShape E.pack b E.ε c i z=roundTailShape E.pack b E.ε c i (projH4 z) by simp [roundTailShape,sacAngular_proj]]
    unfold projectedTailRadius
    rw [roundTail_reconstruct]
    unfold tailMetric affineMetric
    rw [hR,hq,hA]
  · exact affineLapse_quiet b hb s c x (by simpa [w,f,κ,generatorChange] using hbnd.2.le)

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
