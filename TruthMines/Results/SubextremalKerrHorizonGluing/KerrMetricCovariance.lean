module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrOpticalCovariance

/-!
# Half-turn and overlap of the full positive intrinsic metric
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))

private lemma diskNorm {z : Vec4} (hz : z∈strip) : normSq2 (angle z)<4 := by
  simpa only [normSq2,angle] using hz.2

theorem pulseRadius_turn (c : Bool) :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈strip,
      pulseRadius b hb s c R x (halfTurnPolar4 z)=pulseRadius b hb s c R x z := by
  filter_upwards [pulseRadius_solution (X:=X) b hb s c R,pulseOpticalReg (X:=X) b hb s R c]
    with x hY hN
  let Ω := pulseLapse b hb s c x
  let L := pulseAngular b hb s c R x
  have hT : ContDiffOn ℝ 1 halfTurnPolar4 strip := contDiff_halfTurnPolar4.contDiffOn
  have hcoeff (z : Vec4) (hz : z∈strip) :
      speedCoefficient Ω z=speedCoefficient Ω (halfTurnPolar4 z) ∧
      shearCoefficient (L 0) (L 1) (L 2) z=shearCoefficient (L 0) (L 1) (L 2) (halfTurnPolar4 z) := by
    have hzt : halfTurnPolar4 z∈strip := halfTurnPolar4_mem_cylH4.mpr hz
    have htd := (hT.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_num)
    have hl := pulseLapse_turn b hb s x c (diskNorm hz)
    have he : Ω=ᶠ[𝓝 z] fun w=>Ω (halfTurnPolar4 w) := by
      filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz] with w hw
      exact (pulseLapse_turn b hb s x c (diskNorm hw)).symm
    have hx (i : Fin 3) : L i=ᶠ[𝓝 z] fun w=>L i (halfTurnPolar4 w) := by
      filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz] with w hw
      exact (pulseAngular_turn b hb s R x c i (diskNorm hw)).symm
    have hd (i : Fin 3) : pderiv4 1 (L i) z=pderiv4 1 (L i) (halfTurnPolar4 z) := by
      rw [pderiv4_eq_of_eventuallyEq (hx i),
        pderiv4_comp_shift (turn_shift_v z) (hN.adiff b hb s R hzt i) htd]
    have hval (i : Fin 3) : L i z=L i (halfTurnPolar4 z) := (hx i).self_of_nhds
    constructor
    · unfold speedCoefficient
      rw [he.self_of_nhds,pderiv4_eq_of_eventuallyEq he,
        pderiv4_comp_shift (turn_shift_v z) (hN.ldiff b hb s R hzt) htd]
    · simp only [shearCoefficient,sphereMetricVShearSq4,hd,hval]
  intro z hz
  symm
  apply hY.coordinate_change (by omega) hY (W:=strip) (isOpen_cylH4 _ _) Subset.rfl hT
    (fun _ hw=>halfTurnPolar4_mem_cylH4.mpr hw) (fun _ hw=>projH4_mem_cylH4.mpr hw)
    (fun w _=>(projH4_halfTurnPolar4 w).symm) (fun w _ hw=>by simp [halfTurnPolar4,hw])
    (fun w _=>by simp [halfTurnPolar4]) (fun w _=>turn_shift_v w) (hN.matrix b hb s R) hcoeff hz
  exact fun t ht=>rayToZ4_mem_cylH4 (by norm_num) ht hz

theorem pulseMetric_turn (c : Bool) :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈strip,∀ i,
      pulseMetric b hb s c R x i (halfTurnPolar4 z)=pulseMetric b hb s c R x i z := by
  filter_upwards [pulseRadius_turn (X:=X) b hb s R c] with x hx z hz i
  simp only [pulseMetric,hx z hz,pulseAngular_turn b hb s R x c i (diskNorm hz)]

theorem pulseMetric_stereo :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈annulusCylH4 (1/2) (3/2) (1/4),
      pullAngular (angle z) (fun i=>pulseMetric b hb s false R x i (stereoTransition4 z))=
        fun i=>pulseMetric b hb s true R x i z := by
  filter_upwards [pulseRadius_stereo (X:=X) b hb s R,pulseAngular_stereo (X:=X) b hb s R]
    with x hY hA z hz
  have hp : (1/4:ℝ)<normSq2 (angle z) := by simpa only [normSq2,angle] using hz.2
  let w := stereoTransition4 z
  change pullAngular (angle z) ((pulseRadius b hb s false R x w 0)^2•
    (fun i=>pulseAngular b hb s false R x i w))=
      (pulseRadius b hb s true R x z 0)^2•(fun i=>pulseAngular b hb s true R x i z)
  rw [pullAngular_smul,hA z hz.1 hp,hY z hz]

end TruthMines.SubextremalKerrHorizonGluing.Correction
