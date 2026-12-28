module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeSystem
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regular gauge and pole weights
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Latitude

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ## A nonsingular exponential and phase change on the entire closed interval -/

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

/-! ## Moving the angular connection through the pole factors -/

section LatitudeIntertwine

lemma cancel_section {p f g : A} (hp : Nonzero p) (h : p*f = p*g) : f = g := by
  apply ext
  intro z
  have hz := congrArg (ev z) h
  rw [map_mul, map_mul] at hz
  exact mul_left_cancel₀ (hp z) hz

/-- A pair of incident weights p,q, and the weights before and after
four ordinary differentiations of the first amplitude. -/
structure Weights (m : ℝ) (p q a d : A) : Prop where
  nz : Nonzero p
  carrier : p * D a = a * L (plain m) p
  ratio : a * invR^2 * q = p * d

namespace Weights
variable {m : ℝ} {p q a d : A} (w : Weights m p q a d)

include w in
lemma step {b δ : ℝ} {u v : A}
    (h : p*u = (a * frame b m δ) * v) :
    p * D u = (a * frame b m δ) * L (connection b m δ) v := by
  have ht := congrArg D h
  rw [D_mul, D_mul, D_mul, D_frame] at ht
  have hk := w.carrier
  unfold L at hk ⊢
  apply cancel_section w.nz
  linear_combination p * ht - D p * h + frame b m δ * v * hk

include w in
lemma apply_four {b δ : ℝ} {f g : A}
    (h : Equation b m δ (p*f) (q*g)) :
    D (D (D (D (a * (frame b m δ * f))))) = d * (-link b m δ * (frame (-b) (-m) δ * g)) := by
  have h₀ : p * (a * (frame b m δ * f)) = (a * frame b m δ) * (p*f) := by ring
  have h₄ := w.step (w.step (w.step (w.step h₀)))
  apply cancel_section w.nz
  rw [h₄]
  change a * frame b m δ * powerFour _ _ = _
  rw [h]
  calc
    _ = -(a * (frame b m δ * potential b m δ) * q * g) := by ring
    _ = -(a * invR^2 * q * link b m δ * frame (-b) (-m) δ * g) := by
      rw [frame_potential]; ring
    _ = _ := by rw [w.ratio]; ring

end Weights

end LatitudeIntertwine

/-! ## The pole weights for nonzero even modes and the clamped zero mode -/

def pole (s : ℝ) := C s + Z
def heavy (s : ℝ) (k : ℕ) := pole s ^ (k+2) * pole (-s)^k

lemma D_pole (s : ℝ) : D (pole s) = 1 := by simp [pole]

lemma pole_pow (s : ℝ) (n : ℕ) : pole s * D (pole s ^ n) = (n : A) * pole s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D_mul, D_pole, Nat.cast_succ]
    linear_combination pole s * ih

lemma pole_pair {s : ℝ} (hs : s = 1 ∨ s = -1) : pole s * pole (-s) = -radial := by
  rcases hs with rfl | rfl <;> simp [pole, radial] <;> ring

lemma pole_invR {s : ℝ} (hs : s = 1 ∨ s = -1) : pole s * pole (-s) * invR = -1 := by
  have hi : radial * invR = 1 := recip_cancel _
  rw [pole_pair hs]
  linear_combination -hi

lemma pole_nonzero {s : ℝ} (hs : s = 1 ∨ s = -1) : Nonzero (pole s) := by
  intro z
  have hz := congrArg (ev z) (pole_pair hs)
  rw [map_mul, map_neg] at hz
  exact left_ne_zero_of_mul (hz ▸ neg_ne_zero.mpr (radial_ne z))

lemma heavy_nonzero {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) : Nonzero (heavy s k) := by
  have ht : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  intro z
  simp only [heavy, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ (pole_nonzero hs z)) (pow_ne_zero _ (pole_nonzero ht z))

lemma heavy_shift {s m : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ)
    (hm : m = -s*(2*k+2)) :
    pole s * L (plain m) (heavy s k) = (2*(k:A)+4) * heavy s k := by
  have ht : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  have hc : pole (-s) * pole s * plain m = ((k:A)+2)*pole (-s) - k*pole s := by
    rw [mul_comm (pole (-s)), plain, drift, hm]
    push_cast
    have he := pole_invR hs
    calc
      _ = (-(Z+Z) - C ((-s : ℂ)*(2*k+2))) * (pole s * pole (-s) * invR) := by ring
      _ = _ := by
        rw [he]
        simp [pole, map_ofNat]
        ring
  apply cancel_section (pole_nonzero ht)
  have ha := pole_pow s (k+2)
  have hb := pole_pow (-s) k
  push_cast at ha
  rw [L, heavy, D_mul]
  linear_combination pole (-s) * pole (-s)^k * ha +
    pole s * pole s^(k+2) * hb + (pole s^(k+2) * pole (-s)^k) * hc

theorem polar_weights {s m : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ)
    (hm : m = -s*(2*k+2)) :
    Weights m (heavy s k) (heavy (-s) k) (pole s ^ (2*k+4)) (pole s ^ (2*k)) := by
  refine ⟨heavy_nonzero hs k, ?_, ?_⟩
  · have h₁ := pole_pow s (2*k+4)
    have h₂ := heavy_shift hs k hm
    push_cast at h₁
    apply cancel_section (pole_nonzero hs)
    linear_combination heavy s k * h₁ - pole s^(2*k+4) * h₂
  · have hi : (pole s * pole (-s) * invR)^2 = 1 := by rw [pole_invR hs]; norm_num
    simp only [heavy, neg_neg, pow_add, two_mul k]
    linear_combination pole s^k * pole s^2 * pole (-s)^k * pole s^k * pole s^k * hi

lemma clamped_weights : Weights 0 radial radial (radial^2) 1 := by
  have hi : radial * invR = 1 := recip_cancel _
  refine ⟨radial_ne, ?_, ?_⟩
  · have hr : D radial = -(Z+Z) := by simp [radial]
    rw [L, plain, drift, Complex.ofReal_zero, map_zero, zero_mul, sub_zero,
      pow_two, D_mul, hr]
    linear_combination (Z+Z) * radial^2 * hi
  · have he := congrArg (fun a : A => a^2) hi
    linear_combination radial * he

end TruthMines.SubextremalKerrHorizonGluing.Latitude
