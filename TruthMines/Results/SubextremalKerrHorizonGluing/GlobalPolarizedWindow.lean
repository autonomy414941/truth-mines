module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricCutAssembly
public import TruthMines.Results.SubextremalKerrHorizonGluing.RoundChartMetric
public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalTorsionControl

/-!
# A compact polarized window on the actual two-chart sphere

A source-chart shear amplitude is represented by a single intrinsic
Sobolev scalar. On the other chart the trace-free polarization is
conjugated by the orthogonal part of the stereographic Jacobian.
The apparent singularity is outside the support of the amplitude.
The resulting metric is positive, has the round area determinant,
and has smooth parameter-dependent representatives without loss of
angular derivatives.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

def regularJ (p : Pt2) := (p.2^2-p.1^2)/safeRadius p
def regularK (p : Pt2) := -2*p.1*p.2/safeRadius p

def otherE₁ (E : Polarization) (p : Pt2) :=
  (regularJ p^2-regularK p^2)*E.x+2*regularJ p*regularK p*E.y

def otherE₂ (E : Polarization) (p : Pt2) :=
  2*regularJ p*regularK p*E.x+(regularK p^2-regularJ p^2)*E.y

lemma regularJ_smooth : ContDiff ℝ smoothOrder regularJ :=
  (((contDiff_snd.pow 2).sub (contDiff_fst.pow 2)).div safeRadius_smooth fun p=>(safeRadius_pos p).ne')

lemma regularK_smooth : ContDiff ℝ smoothOrder regularK :=
  (((contDiff_const.mul contDiff_fst).mul contDiff_snd).div safeRadius_smooth fun p=>(safeRadius_pos p).ne')

lemma otherE₁_smooth (E : Polarization) : ContDiff ℝ smoothOrder (otherE₁ E) := by
  unfold otherE₁
  exact (((regularJ_smooth.pow 2).sub (regularK_smooth.pow 2)).mul contDiff_const).add
    ((((contDiff_const.mul regularJ_smooth).mul regularK_smooth)).mul contDiff_const)

lemma otherE₂_smooth (E : Polarization) : ContDiff ℝ smoothOrder (otherE₂ E) := by
  unfold otherE₂
  exact ((((contDiff_const.mul regularJ_smooth).mul regularK_smooth)).mul contDiff_const).add
    (((regularK_smooth.pow 2).sub (regularJ_smooth.pow 2)).mul contDiff_const)

lemma regularJ_eq {p : Pt2} (hp : 1/16<normSq2 p) :
    regularJ p=normSq2 p*stereoJac2D11 p := by
  have hn : normSq2 p≠0 := by linarith
  unfold regularJ stereoJac2D11
  rw [safeRadius_eq hp]
  field_simp [hn]

lemma regularK_eq {p : Pt2} (hp : 1/16<normSq2 p) :
    regularK p=normSq2 p*stereoJac2D12 p := by
  have hn : normSq2 p≠0 := by linarith
  unfold regularK stereoJac2D12
  rw [safeRadius_eq hp]
  field_simp [hn]

lemma otherE_unit (E : Polarization) {p : Pt2} (hp : 1/16<normSq2 p) :
    otherE₁ E p^2+otherE₂ E p^2=1 := by
  have hn : normSq2 p≠0 := by linarith
  have hJ : regularJ p^2+regularK p^2=1 := by
    rw [regularJ_eq hp,regularK_eq hp]
    have hj := (stereoJac2D_orthog hn).1
    field_simp [hn] at hj
    linear_combination hj
  unfold otherE₁ otherE₂
  calc
    _=(regularJ p^2+regularK p^2)^2*(E.x^2+E.y^2) := by ring
    _=1 := by rw [hJ,E.unit]; norm_num

def frameX (source c : Bool) (E : Polarization) (p : Pt2) :=
  if c=source then E.x else otherE₁ E p

def frameY (source c : Bool) (E : Polarization) (p : Pt2) :=
  if c=source then E.y else otherE₂ E p

lemma frameX_smooth (source c : Bool) (E : Polarization) :
    ContDiff ℝ smoothOrder (frameX source c E) := by
  change ContDiff ℝ smoothOrder (fun p : Pt2=>if c=source then E.x else otherE₁ E p)
  by_cases h : c=source
  · simpa [h] using (contDiff_const (c:=E.x):ContDiff ℝ smoothOrder (fun _ : Pt2=>E.x))
  · simpa [h] using otherE₁_smooth E

lemma frameY_smooth (source c : Bool) (E : Polarization) :
    ContDiff ℝ smoothOrder (frameY source c E) := by
  change ContDiff ℝ smoothOrder (fun p : Pt2=>if c=source then E.y else otherE₂ E p)
  by_cases h : c=source
  · simpa [h] using (contDiff_const (c:=E.y):ContDiff ℝ smoothOrder (fun _ : Pt2=>E.y))
  · simpa [h] using otherE₂_smooth E

lemma frame_unit (source c : Bool) (E : Polarization) {p : Pt2}
    (hp : c=source ∨ 1/16<normSq2 p) :
    frameX source c E p^2+frameY source c E p^2=1 := by
  by_cases h : c=source
  · simpa [frameX,frameY,h] using E.unit
  · simpa [frameX,frameY,h] using otherE_unit E (hp.resolve_left h)

def windowShape (source c : Bool) (E : Polarization) (ρ : ℝ) (p : Pt2) : Fin 3→ℝ :=
  roundAreaWeight2 p•(![Real.cosh ρ+frameX source c E p*Real.sinh ρ,
      frameY source c E p*Real.sinh ρ,
      Real.cosh ρ-frameX source c E p*Real.sinh ρ]:Fin 3→ℝ)

lemma windowShape_zero (source c : Bool) (E : Polarization) (p : Pt2) :
    windowShape source c E 0 p=roundMetric p := by
  simp [windowShape,roundMetric]

lemma windowShape_native (source : Bool) (E : Polarization) (ρ : ℝ) (p : Pt2) :
    windowShape source source E ρ p=
      roundAreaWeight2 p•(![Real.cosh ρ+E.x*Real.sinh ρ,E.y*Real.sinh ρ,
        Real.cosh ρ-E.x*Real.sinh ρ]:Fin 3→ℝ) := by
  simp [windowShape,frameX,frameY]

lemma windowShape_det (source c : Bool) (E : Polarization) (ρ : ℝ) (p : Pt2)
    (h : ρ=0 ∨ c=source ∨ 1/16<normSq2 p) :
    angularDet (windowShape source c E ρ p)=(roundAreaWeight2 p)^2 := by
  rcases h with rfl|h
  · rw [windowShape_zero,roundMetric_det]
  · have hu := frame_unit source c E h
    change (roundAreaWeight2 p*(Real.cosh ρ+frameX source c E p*Real.sinh ρ))*
      (roundAreaWeight2 p*(Real.cosh ρ-frameX source c E p*Real.sinh ρ))-
      (roundAreaWeight2 p*(frameY source c E p*Real.sinh ρ))^2=(roundAreaWeight2 p)^2
    linear_combination (roundAreaWeight2 p)^2*Real.cosh_sq_sub_sinh_sq ρ-
      (roundAreaWeight2 p*Real.sinh ρ)^2*hu

lemma windowShape_pos (source c : Bool) (E : Polarization) (ρ : ℝ) (p : Pt2)
    (h : ρ=0 ∨ c=source ∨ 1/16<normSq2 p) :
    0<windowShape source c E ρ p 0 := by
  rcases h with rfl|h
  · simpa [windowShape_zero,roundMetric] using roundAreaWeight2_pos p
  · have hu := frame_unit source c E h
    let E' : Polarization := ⟨frameX source c E p,frameY source c E p,hu⟩
    have hf := E'.pos (fun _=>1) (F:=fun _=>roundAreaWeight2 p) (z:=mkVec4 0 0 p.1 p.2)
      (roundAreaWeight2_pos p) (fun _=>ρ)
    simpa [shear,windowShape,E'] using hf

/-- The opposite-chart formula is the actual conformal Jacobian
pullback of the source angular metric, including at points where the
compactly supported pulse is identically zero. -/
theorem windowShape_other (source : Bool) (E : Polarization) (ρ : ℝ) {p : Pt2}
    (hp : normSq2 p≠0) (hr : ρ=0 ∨ 1/16<normSq2 p) :
    windowShape source (!source) E ρ p=
      pullAngular p (windowShape source source E ρ (stereoTransition2 p)) := by
  rcases hr with rfl|hr
  · simpa only [windowShape_zero] using (roundMetric_pull hp).symm
  · have hn : (!source)≠source := by cases source <;> decide
    obtain ⟨hJ,hq⟩ := stereoJac2D_orthog hp
    have hq' : roundAreaWeight2 (stereoTransition2 p)=roundAreaWeight2 p*(normSq2 p)^2 := by
      change roundAreaWeight2 (stereoTransition2 p)*(1/(normSq2 p)^2)=roundAreaWeight2 p at hq
      field_simp [hp] at hq
      linarith
    rw [windowShape_native,windowShape,frameX,frameY,ite_eq_right hn,ite_eq_right hn]
    unfold otherE₁ otherE₂
    rw [regularJ_eq hr,regularK_eq hr,pullAngular_smul,hq']
    funext i
    fin_cases i <;> simp [pullAngular,Pi.smul_apply,smul_eq_mul]
    all_goals field_simp [hp] at hJ
    all_goals try ring
    all_goals linear_combination -(Real.cosh ρ*roundAreaWeight2 p)*hJ

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
