module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeSystem
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A nonsingular exponential and phase change on the entire closed interval
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


def phase (t : ℂ) (z : ℝ) := Complex.exp (t*z)

def phaseA (t : ℂ) : A :=
  sectionOf (phase t) (contDiffOn_const.mul Complex.ofRealCLM.contDiff.contDiffOn).cexp

@[simp] lemma ev_phase (z : inside) (t : ℂ) : ev z (phaseA t) = Complex.exp (t*z.val) := rfl

lemma D_phase (t : ℂ) : D (phaseA t) = C t * phaseA t := by
  refine D_eq (u := phase t) (fun _ => rfl) ?_
  intro z
  simpa [phase, mul_comm] using! ((Complex.ofRealCLM.hasDerivAt (x := z.val)).const_mul t).cexp

def frame (b m δ : ℝ) : A :=
  phaseA (rate b m δ) * T (-b) * invT b

def rotate (b m δ : ℝ) (f : Fn) : Fn := fun z =>
  phase (rate b m δ) z * (1 + spin (-b) * z) * (1 + spin b * z)⁻¹ * f z

lemma t_ne (b z : ℝ) : 1 + spin b * z ≠ 0 := by
  intro he
  have he' := congrArg Complex.re he
  simp [spin] at he'

lemma rotate_regular {f : Fn} (hf : Regular f) (b m δ : ℝ) :
    Regular (rotate b m δ f) := by
  have hc (a : ℝ) : Regular (fun z => 1 + spin a * z) :=
    contDiffOn_const.add (contDiffOn_const.mul Complex.ofRealCLM.contDiff.contDiffOn)
  have he : Regular (phase (rate b m δ)) :=
    (contDiffOn_const.mul Complex.ofRealCLM.contDiff.contDiffOn).cexp
  exact ((he.mul (hc (-b))).mul ((hc b).inv (fun z _ => t_ne b z))).mul hf

lemma rotate_restrict {f : Fn} (hf : Regular f) (b m δ : ℝ) :
    restrict (rotate b m δ f) (rotate_regular hf b m δ) = frame b m δ * restrict f hf := by
  apply ext
  intro z
  simp [frame, invT, T, rotate, phase]

lemma rotate_zero {f : Fn} {b m δ z : ℝ} (h : rotate b m δ f z = 0) : f z = 0 := by
  simpa [rotate, phase, t_ne, Complex.exp_ne_zero] using h

def plain (m : ℝ) := drift - C m * invR

lemma D_frame (b m δ : ℝ) :
    D (frame b m δ) = frame b m δ * (connection b m δ - plain m) := by
  simp only [frame, connection, plain, D_mul, D_phase, D_T', D_invT]
  ring

def link (b m δ : ℝ) := C (6 * frequency b m δ) * phaseA (2*rate b m δ)

@[simp] lemma ev_link (z : inside) (b m δ : ℝ) : ev z (link b m δ) = coupling b m δ z := by
  simp [link, coupling]

lemma link_neg (b m δ : ℝ) (z : inside) :
    ev z (link (-b) (-m) δ) = coupling b m δ (-z.val) := by
  simp [coupling, link, freq_neg, rate_neg]

lemma phase_shift (l : ℂ) : phaseA l = phaseA (2*l)*phaseA (-l) := by
  apply ext
  intro z
  rw [map_mul, ev_phase, ev_phase, ev_phase, ← Complex.exp_add]
  congr 1
  ring

lemma frame_potential (b m δ : ℝ) : frame b m δ * potential b m δ =
    invR^2 * link b m δ * frame (-b) (-m) δ := by
  simp only [frame, potential, neg_neg, link, rate_neg]
  rw [phase_shift (rate b m δ)]
  have hp : T b * invT b = 1 := recip_cancel _
  have hm : T (-b) * invT (-b) = 1 := recip_cancel _
  have e : T (-b) * invT b * (T b * invT (-b)) ^ 2 = T b * invT (-b) := by
    calc
      _ = (T b * invT b) * (T (-b) * invT (-b)) * (T b * invT (-b)) := by ring
      _ = _ := by rw [hp, hm, one_mul, one_mul]
  linear_combination
    phaseA (2*rate b m δ) * phaseA (-rate b m δ) * C (6*frequency b m δ) * invR^2 * e

end TruthMines.SubextremalKerrHorizonGluing.Latitude
