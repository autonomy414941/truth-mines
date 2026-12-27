module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricTorsionInverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.ChartTorsionSolver
public import TruthMines.Results.SubextremalKerrHorizonGluing.QuadratureControl

/-!
# Five independent windows for the complete local torsion covector

The localized divergence inverse supplies two true polarization
amplitudes. Three compact quadratic gradients cancel its annular
commutator. All five contributions have positive quadratic optical
cost and their remaining torsion is the exact differential of the
sum of their scalar fluxes.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Pulse TruthMines.BlackHoleUniqueness Superposition Rotation

variable {s : ℕ} (hs : 2≤s) (b : Bool) (u : Disk.Pair s)

lemma densityPair_finite {r : ℕ} (hr : r+2≤s+1) (i : Bool) :
    ContDiffOn ℝ (r : WithTop ℕ∞) (densityPair hs b u i) (stereoDisk2 4) := by
  cases i
  · exact contDiffOn_evalChartH_stereoDisk2_four hr _ _
  · exact contDiffOn_evalChartH_stereoDisk2_four hr _ _

lemma finite_of_compact {r : ℕ} {f : Pt2→ℝ}
    (hf : ContDiffOn ℝ (r : WithTop ℕ∞) f (stereoDisk2 4))
    (hz : ∀ p,3<normSq2 p→f p=0) :
    ContDiff ℝ (r : WithTop ℕ∞) f := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : normSq2 p<4
  · exact hf.contDiffAt ((Disk.isOpen 4).mem_nhds hp)
  · have hn : Continuous normSq2 := by unfold normSq2; fun_prop
    have hp' : 3<normSq2 p := by linarith
    apply ContDiffAt.congr_of_eventuallyEq contDiffAt_const
    filter_upwards [(isOpen_lt continuous_const hn).mem_nhds hp'] with q hq
    exact hz q hq

lemma localizedAmplitude_supported (i : Bool) {p : Pt2} (hp : 3≤normSq2 p) :
    localizedAmplitude hs b u i p=0 := by
  simp [localizedAmplitude,localCut_zero hp]

lemma localizedAmplitude_finite {r : ℕ} (hr : r+2≤s+1) (i : Bool) :
    ContDiff ℝ (r : WithTop ℕ∞) (localizedAmplitude hs b u i) := by
  apply finite_of_compact _ (fun p hp=>localizedAmplitude_supported hs b u i hp.le)
  have hc : ContDiff ℝ (r : WithTop ℕ∞) cutMultiplier := cutMultiplier_smooth.of_le (by simp)
  have h := hc.contDiffOn.mul (densityPair_finite hs b u hr i)
  exact h.congr fun p hp=>by unfold localizedAmplitude cutMultiplier; ring

lemma errorX_finite {r : ℕ} (hr : r+2≤s+1) :
    ContDiff ℝ (r : WithTop ℕ∞) (errorX hs b u) := by
  apply finite_of_compact _ (fun p hp=>(error_quiet hs b u (Or.inr hp)).1)
  have hX : ContDiff ℝ (r : WithTop ℕ∞) commutatorX := commutatorX_smooth.of_le (by simp)
  have hY : ContDiff ℝ (r : WithTop ℕ∞) commutatorY := commutatorY_smooth.of_le (by simp)
  exact ((hX.contDiffOn.mul (densityPair_finite hs b u hr false)).add
    (hY.contDiffOn.mul (densityPair_finite hs b u hr true))).congr
      fun p hp=>by unfold errorX commutatorX commutatorY; ring

lemma errorY_finite {r : ℕ} (hr : r+2≤s+1) :
    ContDiff ℝ (r : WithTop ℕ∞) (errorY hs b u) := by
  apply finite_of_compact _ (fun p hp=>(error_quiet hs b u (Or.inr hp)).2)
  have hX : ContDiff ℝ (r : WithTop ℕ∞) commutatorX := commutatorX_smooth.of_le (by simp)
  have hY : ContDiff ℝ (r : WithTop ℕ∞) commutatorY := commutatorY_smooth.of_le (by simp)
  exact ((hX.contDiffOn.mul (densityPair_finite hs b u hr true)).sub
    (hY.contDiffOn.mul (densityPair_finite hs b u hr false))).congr
      fun p hp=>by unfold errorY commutatorX commutatorY; ring

def annularCorrection (i j : Fin 2) :=
  annularCoeff (errorX hs b u) (errorY hs b u) i j

lemma annularCorrection_finite {r : ℕ} (hr : r+2≤s+1) (i j : Fin 2) :
    ContDiff ℝ (r : WithTop ℕ∞) (annularCorrection hs b u i j) := by
  have hX : ContDiff ℝ (r : WithTop ℕ∞) (coefficientX i j) := (coefficientX_smooth i j).of_le (by simp)
  have hY : ContDiff ℝ (r : WithTop ℕ∞) (coefficientY i j) := (coefficientY_smooth i j).of_le (by simp)
  convert (hX.mul (errorX_finite hs b u hr)).add (hY.mul (errorY_finite hs b u hr)) using 1
  funext p
  exact coefficient_linear _ _ i j p

lemma annularCorrection_supported (i j : Fin 2) {p : Pt2} (hp : 3<normSq2 p) :
    annularCorrection hs b u i j p=0 := by
  obtain ⟨hX,hY⟩ := error_quiet hs b u (Or.inr hp)
  unfold annularCorrection
  rw [coefficient_linear,hX,hY]
  ring

theorem annular_gradient_cancel (p : Pt2) :
    errorX hs b u p=
      annularCorrection hs b u 0 0 p*pderivX (baseline 0) p+
      annularCorrection hs b u 0 1 p*pderivX (baseline 1) p+
      annularCorrection hs b u 1 1 p*pderivX (baseline 2) p ∧
    errorY hs b u p=
      annularCorrection hs b u 0 0 p*pderivY (baseline 0) p+
      annularCorrection hs b u 0 1 p*pderivY (baseline 1) p+
      annularCorrection hs b u 1 1 p*pderivY (baseline 2) p := by
  by_cases hp : normSq2 p<13/4
  · obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := baseline_gradient hp
    rw [h₀,h₁,h₂,h₃,h₄,h₅]
    simpa [annularCorrection] using error_correction hs b u p
  · have hp' : 3<normSq2 p := by linarith
    obtain ⟨hX,hY⟩ := error_quiet hs b u (Or.inr hp')
    simp [hX,hY,annularCorrection_supported hs b u _ _ hp']

def primaryAmplitude (i : Bool) (o : ℝ) (p : Pt2) :=
  localizedAmplitude hs b u i p/gain Waveform.seed o

def quadratureAmplitude (i j : Fin 2) (o : ℝ) (p : Pt2) :=
  annularCorrection hs b u i j p/quadGain o

lemma primaryAmplitude_smooth {r : ℕ} (hr : r+2≤s+1) (i : Bool) (o : ℝ) :
    ContDiff ℝ (r : WithTop ℕ∞) (primaryAmplitude hs b u i o) :=
  (localizedAmplitude_finite hs b u hr i).div_const _

lemma quadratureAmplitude_smooth {r : ℕ} (hr : r+2≤s+1) (i j : Fin 2) (o : ℝ) :
    ContDiff ℝ (r : WithTop ℕ∞) (quadratureAmplitude hs b u i j o) :=
  (annularCorrection_finite hs b u hr i j).div_const _

lemma primary_weighted (hregular : 3≤s) (i : Bool) (o : ℝ) (p : Pt2) :
    gain Waveform.seed o*weightedX (primaryAmplitude hs b u i o) p=
      weightedX (localizedAmplitude hs b u i) p ∧
    gain Waveform.seed o*weightedY (primaryAmplitude hs b u i o) p=
      weightedY (localizedAmplitude hs b u i) p := by
  have h := (localizedAmplitude_finite hs b u (r:=1) (by omega) i).differentiable one_ne_zero p
  have hg := (gain_seed_pos o).ne'
  unfold weightedX weightedY primaryAmplitude
  rw [pderivX_div h (differentiableAt_const _) hg,pderivY_div h (differentiableAt_const _) hg,
    pderivX_const,pderivY_const]
  constructor <;> field_simp [hg] <;> ring

lemma quadrature_gain (i j : Fin 2) (o : ℝ) (p : Pt2) :
    quadGain o*quadratureAmplitude hs b u i j o p=annularCorrection hs b u i j p := by
  unfold quadratureAmplitude
  field_simp [(quadGain_pos o).ne']

/-- The non-gradient part of the two primary and three correction
windows is exactly the localized prescribed Cartesian covector. -/
theorem five_window_force (hregular : 3≤s)
    (hodd : ∀ p,normSq2 p<4→
      eval hs b (halfTurn2 p) u.1= -eval hs b p u.1 ∧
      eval hs b (halfTurn2 p) u.2= -eval hs b p u.2)
    (o₀ o₁ o₂ o₃ o₄ : ℝ) {p : Pt2} (hp : normSq2 p<4) :
    let A := primaryAmplitude hs b u false o₀
    let B := primaryAmplitude hs b u true o₁
    let C := quadratureAmplitude hs b u 0 0 o₂
    let D := quadratureAmplitude hs b u 0 1 o₃
    let E := quadratureAmplitude hs b u 1 1 o₄
    gain Waveform.seed o₀*weightedX A p+
      gain Waveform.seed o₁*weightedY B p-
      quadGain o₂*C p*pderivX (baseline 0) p-
      quadGain o₃*D p*pderivX (baseline 1) p-
      quadGain o₄*E p*pderivX (baseline 2) p=localCut p*eval hs b p u.1 ∧
    -gain Waveform.seed o₀*weightedY A p+
      gain Waveform.seed o₁*weightedX B p-
      quadGain o₂*C p*pderivY (baseline 0) p-
      quadGain o₃*D p*pderivY (baseline 1) p-
      quadGain o₄*E p*pderivY (baseline 2) p=localCut p*eval hs b p u.2 := by
  dsimp only
  obtain ⟨hX,hY⟩ := localized_spec hs b u hodd hp
  obtain ⟨aX,aY⟩ := annular_gradient_cancel hs b u p
  obtain ⟨gX,gY⟩ := primary_weighted hs b u hregular false o₀ p
  obtain ⟨kX,kY⟩ := primary_weighted hs b u hregular true o₁ p
  have q₀ := quadrature_gain hs b u 0 0 o₂ p
  have q₁ := quadrature_gain hs b u 0 1 o₃ p
  have q₂ := quadrature_gain hs b u 1 1 o₄ p
  constructor
  · rw [gX,kY,q₀,q₁,q₂]
    linarith
  · rw [neg_mul,gY,kX,q₀,q₁,q₂]
    linarith

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
