module

public import TruthMines.Results.SubextremalKerrHorizonGluing.GlobalPolarizedWindow
public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricRayIntegral

/-!
# Sobolev-parametric global metric windows

A window consists only of geometric control data, not an assumed
solution. Its two scalar amplitudes have intrinsic representatives,
a genuine source chart and a compact support away from the opposite
pole. The pulse produces the true positive determinant-one shape
with a fixed polarization in its source chart.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

structure SphereWindow (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (s : ℕ) where
  source : Bool
  pol : Polarization
  center : ℝ
  f : Waveform
  g : Waveform
  A : X→H s
  B : X→H s
  smoothA : ContDiff ℝ ∞ A
  smoothB : ContDiff ℝ ∞ B
  quietA : ∀ x p,normSq2 p<1/4→eval (by omega) (!source) p (A x)=0
  quietB : ∀ x p,normSq2 p<1/4→eval (by omega) (!source) p (B x)=0

namespace SphereWindow

variable (W : SphereWindow X s)

def amplitude (c : Bool) (x : X) (p : Pt2) :=
  eval (by omega) c p (W.A x)

def quadrature (c : Bool) (x : X) (p : Pt2) :=
  eval (by omega) c p (W.B x)

def rho (c : Bool) (x : X) (z : Vec4) :=
  W.amplitude c x (angle z)*W.f (z 1-W.center)+
  W.quadrature c x (angle z)*W.g (z 1-W.center)

def rhoV (c : Bool) (x : X) (z : Vec4) :=
  W.amplitude c x (angle z)*W.f.diff (z 1-W.center)+
  W.quadrature c x (angle z)*W.g.diff (z 1-W.center)

lemma amplitude_stereo (c : Bool) (x : X) {p : Pt2} (hp : normSq2 p≠0) :
    W.amplitude (!c) x (stereoTransition2 p)=W.amplitude c x p :=
  Disk.eval_switch (by omega) c (W.A x) hp

lemma quadrature_stereo (c : Bool) (x : X) {p : Pt2} (hp : normSq2 p≠0) :
    W.quadrature (!c) x (stereoTransition2 p)=W.quadrature c x p :=
  Disk.eval_switch (by omega) c (W.B x) hp

lemma rho_stereo (c : Bool) (x : X) (t : ℝ) {p : Pt2} (hp : normSq2 p≠0) :
    W.rho (!c) x (mkVec4 0 t (stereoTransition2 p).1 (stereoTransition2 p).2)=
      W.rho c x (mkVec4 0 t p.1 p.2) := by
  simp only [rho,angle,mkVec4_one,mkVec4_two,mkVec4_three,Prod.mk.eta]
  rw [W.amplitude_stereo c x hp,W.quadrature_stereo c x hp]

lemma rho_other_zero (x : X) {z : Vec4} (hp : normSq2 (angle z)<1/4) :
    W.rho (!W.source) x z=0 := by
  simp [rho,amplitude,quadrature,W.quietA x _ hp,W.quietB x _ hp]

lemma rhoV_other_zero (x : X) {z : Vec4} (hp : normSq2 (angle z)<1/4) :
    W.rhoV (!W.source) x z=0 := by
  simp [rhoV,amplitude,quadrature,W.quietA x _ hp,W.quietB x _ hp]

lemma rho_off (c : Bool) (x : X) {z : Vec4} (hz : 1/16 < |z 1-W.center|) :
    W.rho c x z=0 := by simp [rho,W.f.off _ hz,W.g.off _ hz]

lemma rhoV_off (c : Bool) (x : X) {z : Vec4} (hz : 1/16 < |z 1-W.center|) :
    W.rhoV c x z=0 := by simp [rhoV,W.f.diff.off _ hz,W.g.diff.off _ hz]

lemma rho_angular_regular (c : Bool) (x : X) (z : Vec4) (hz : normSq2 (angle z)<4) :
    ContDiffAt ℝ 2 (W.rho c x) z := by
  have ha : ContDiffAt ℝ 2 (evalChartH (s+5) (by omega) (W.A x) c) (angle z) := by
    apply ContDiffAt.of_le _ (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
    exact (contDiffOn_evalChartH_stereoDisk2_four (s:=s+5) (k:=2) (by omega) (W.A x) c).contDiffAt
      ((Disk.isOpen 4).mem_nhds hz)
  have hb : ContDiffAt ℝ 2 (evalChartH (s+5) (by omega) (W.B x) c) (angle z) := by
    apply ContDiffAt.of_le _ (by norm_num : (2:WithTop ℕ∞)≤((2:ℕ):WithTop ℕ∞))
    exact (contDiffOn_evalChartH_stereoDisk2_four (s:=s+5) (k:=2) (by omega) (W.B x) c).contDiffAt
      ((Disk.isOpen 4).mem_nhds hz)
  have ht : ContDiffAt ℝ 2 (fun w : Vec4=>w 1-W.center) z :=
    ((coordCLM4 1).contDiff.sub contDiff_const).contDiffAt
  have hp : ContDiffAt ℝ 2 angle z :=
    (((coordCLM4 2).contDiff.prodMk (coordCLM4 3).contDiff).contDiffAt)
  unfold rho amplitude quadrature
  simp only [eval_apply]
  simpa only [Function.comp_apply] using ((ha.comp z hp).mul ((W.f.smooth.of_le (by simp)).contDiffAt.comp z ht)).add
    ((hb.comp z hp).mul ((W.g.smooth.of_le (by simp)).contDiffAt.comp z ht))

theorem rho_time (c : Bool) (x : X) (z : Vec4) (hz : normSq2 (angle z)<4) :
    pderiv4 1 (W.rho c x) z=W.rhoV c x z := by
  have hd := (W.rho_angular_regular c x z hz).differentiableAt (by norm_num)
  apply pderiv4_eq_of_hasDerivAt hd
  have he : (fun t : ℝ=>W.rho c x (z+t•basisVec4 1))=
      (fun t=>W.amplitude c x (angle z)*W.f (z 1+t-W.center)+
        W.quadrature c x (angle z)*W.g (z 1+t-W.center)) := by
    funext t
    simp [rho,angle,basisVec4_apply]
  rw [he]
  have ht : HasDerivAt (fun t : ℝ=>z 1+t-W.center) 1 0 :=
    ((hasDerivAt_id (0:ℝ)).const_add (z 1)).sub_const W.center
  have hf := ((W.f.derivative (z 1+0-W.center)).comp 0 ht).const_mul (W.amplitude c x (angle z))
  have hg := ((W.g.derivative (z 1+0-W.center)).comp 0 ht).const_mul (W.quadrature c x (angle z))
  simpa [rhoV,Function.comp_def] using hf.fun_add hg

lemma amplitude_rep (P : Patch) :
    Rep P s (fun x z=>W.amplitude P.chart x (angle z)) :=
  Rep.of_read (U:=fun q=>W.A q.1) (W.smoothA.comp contDiff_fst)

lemma quadrature_rep (P : Patch) :
    Rep P s (fun x z=>W.quadrature P.chart x (angle z)) :=
  Rep.of_read (U:=fun q=>W.B q.1) (W.smoothB.comp contDiff_fst)

lemma waveform_rep (P : Patch) (f : Waveform) :
    Rep (X:=X) P s (fun _ z=>f (z 1-W.center)) :=
  Rep.scalar (a:=fun q : X×ℝ=>f (q.2-W.center)) (f.smooth.comp (contDiff_snd.sub contDiff_const))

theorem rho_rep (P : Patch) : Rep P s (W.rho P.chart) :=
  ((W.amplitude_rep P).mul (W.waveform_rep P W.f)).add
    ((W.quadrature_rep P).mul (W.waveform_rep P W.g))

theorem rhoV_rep (P : Patch) : Rep P s (W.rhoV P.chart) :=
  ((W.amplitude_rep P).mul (W.waveform_rep P W.f.diff)).add
    ((W.quadrature_rep P).mul (W.waveform_rep P W.g.diff))

def shape (c : Bool) (x : X) (z : Vec4) :=
  windowShape W.source c W.pol (W.rho c x z) (angle z)

theorem shape_det (c : Bool) (x : X) (z : Vec4) :
    angularDet (W.shape c x z)=(roundAreaWeight2 (angle z))^2 := by
  apply windowShape_det
  by_cases hc : c=W.source
  · exact Or.inr (Or.inl hc)
  · have he : c= !W.source := by cases hW : W.source <;> cases c <;> simp_all
    by_cases hp : 1/16<normSq2 (angle z)
    · exact Or.inr (Or.inr hp)
    · exact Or.inl (he ▸ W.rho_other_zero x (by linarith))

theorem shape_pos (c : Bool) (x : X) (z : Vec4) :
    0<W.shape c x z 0 := by
  apply windowShape_pos
  by_cases hc : c=W.source
  · exact Or.inr (Or.inl hc)
  · have he : c= !W.source := by cases hW : W.source <;> cases c <;> simp_all
    by_cases hp : 1/16<normSq2 (angle z)
    · exact Or.inr (Or.inr hp)
    · exact Or.inl (he ▸ W.rho_other_zero x (by linarith))

theorem shape_off (c : Bool) (x : X) {z : Vec4} (hz : 1/16 < |z 1-W.center|) :
    W.shape c x z=roundMetric (angle z) := by
  rw [shape,W.rho_off c x hz,windowShape_zero]

lemma coeff_rep (P : Patch) {f : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) :
    Rep (X:=X) P s (fun _ z=>f (angle z)) := by
  simpa only [mul_one] using ((CutRep.const (X:=X) (b:=P.chart) (s:=s) 1).coeff hf).slab P rfl

theorem shape_rep (P : Patch) (i : Fin 3) : Rep P s (fun x z=>W.shape P.chart x z i) := by
  have h := W.rho_rep P
  have hC := h.map Real.contDiff_cosh
  have hS := h.map Real.contDiff_sinh
  have hQ := coeff_rep (X:=X) (s:=s) P contDiff_roundAreaWeight2
  have hX := coeff_rep (X:=X) (s:=s) P (frameX_smooth W.source P.chart W.pol)
  have hY := coeff_rep (X:=X) (s:=s) P (frameY_smooth W.source P.chart W.pol)
  fin_cases i <;> simp [shape,windowShape,Pi.smul_apply,smul_eq_mul]
  · exact hQ.mul (hC.add (hX.mul hS))
  · exact hQ.mul (hY.mul hS)
  · exact hQ.mul (hC.sub (hX.mul hS))

end SphereWindow

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
