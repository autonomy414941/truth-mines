module

public import TruthMines.Results.SubWeyl.Room
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integration by parts

We use the same global identity in the nonstationary region and for
differentiating the normalized stationary integral. The amplitude
vanishes outside a compact set. The phase need not have compact support.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology MeasureTheory Real
open scoped ContDiff

def oscInt (p : ℝ) (φ : ℝ → ℝ) (b : ℝ → ℂ) :=
  ∫ x, wave (p * φ x) * b x

variable {p : ℝ} {φ : ℝ → ℝ} {b d : ℝ → ℂ}

theorem Smooth.dx (h : Smooth b) : Smooth (deriv b) :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2,h.2.deriv⟩

theorem Smooth.mul (h : Smooth b) (hd : ContDiff ℝ ∞ d) :
    Smooth (fun x => b x * d x) := ⟨h.1.mul hd,h.2.mul_right⟩

theorem Smooth.left (h : Smooth b) (hd : ContDiff ℝ ∞ d) :
    Smooth (fun x => d x * b x) := ⟨hd.mul h.1,h.2.mul_left⟩

theorem Smooth.add (h : Smooth b) (hd : Smooth d) :
    Smooth (fun x => b x + d x) := ⟨h.1.add hd.1,h.2.add hd.2⟩

theorem Smooth.deriv_phase (h : Smooth b) (hφ : ContDiff ℝ ∞ φ) :
    Smooth (fun x => (↑(deriv φ x) : ℂ) * b x) :=
  h.left (Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.mp hφ).2)

theorem Smooth.wave_mul (h : Smooth b) (p : ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Smooth (fun x => wave (p*φ x) * b x) := h.left (wave_smooth.comp (contDiff_const.mul hφ))

theorem osc_add (p : ℝ) (hφ : ContDiff ℝ ∞ φ) (hb : Smooth b) (hd : Smooth d) :
    oscInt p φ (fun x => b x+d x) = oscInt p φ b + oscInt p φ d := by
  simp only [oscInt,mul_add]
  exact integral_add (hb.wave_mul p hφ).int (hd.wave_mul p hφ).int

theorem osc_scale (p : ℝ) (φ : ℝ → ℝ) (b : ℝ → ℂ) (c : ℂ) :
    oscInt p φ (fun x => c*b x) = c * oscInt p φ b := by
  rw [oscInt,oscInt,← integral_const_mul]
  congr 1
  ext1 x
  ring

theorem osc_ibp (p : ℝ) (hφ : ContDiff ℝ ∞ φ) (hb : Smooth b) :
    oscInt p φ (deriv b) =
      -(spin p * oscInt p φ (fun x => (↑(deriv φ x) : ℂ) * b x)) := by
  let u := fun x => wave (p * φ x)
  have hu : ContDiff ℝ ∞ u := wave_smooth.comp (contDiff_const.mul hφ)
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (v := b) (u' := deriv u) (v' := deriv b)
    (fun x _ => (hu.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hb.1.differentiable (by simp) x).hasDerivAt)
    (hb.dx.left hu).int (hb.left hu').int (hb.left hu).int
  change (∫ x, u x * deriv b x) = _
  rw [he,oscInt,← integral_const_mul]
  congr 2
  ext1 x
  have hd : deriv u x = wave (p * φ x) * (spin p * ↑(deriv φ x)) :=
    (wave_deriv p (hφ.differentiable (by simp) x)).deriv
  rw [hd]
  ring

theorem osc_abs (p : ℝ) (φ : ℝ → ℝ) (b : ℝ → ℂ) :
    ‖oscInt p φ b‖ ≤ ∫ x, ‖b x‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,norm_wave,one_mul,le_refl]

end TruthMines.Results.SubWeyl
