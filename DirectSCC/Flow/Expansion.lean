module

public import DirectSCC.Flow.Entry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Trace and volume rates in an arbitrary Jacobi basis -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ}
  {G B : ℝ → Matrix ι ι ℝ} {X Y : Matrix ι ι ℝ}

def expansion (G B : ℝ → Matrix ι ι ℝ) (s : ℝ) := ((G s)⁻¹ * B s).trace

lemma volume_rate (hd : IsUnit (G t).det) (hg : EntryRate G (B t + B t) t) :
    HasDerivAt (fun z => Real.sqrt |(G z).det|)
      (Real.sqrt |(G t).det| * expansion G B t) t := by
  have h := hg.mass hd
  rw [mul_add,Matrix.trace_add] at h
  refine h.congr_deriv ?_
  unfold expansion
  ring

lemma expansion_eq (hd : IsUnit (G t).det) (hX : B t = G t * X) :
    expansion G B t = X.trace := by
  unfold expansion
  rw [hX,Matrix.nonsing_inv_mul_cancel_left _ _ hd]

lemma expansion_rate (hd : IsUnit (G t).det) (hg : EntryRate G (B t + B t) t)
    (hX : B t = G t * X) (hb : EntryRate B (G t * (X * X - Y)) t) :
    HasDerivAt (expansion G B) (- (X * X).trace - Y.trace) t := by
  have hr := (hg.solve hb hd).trace
  have he : G t * (X * X - Y) - (B t + B t) * ((G t)⁻¹ * B t) =
      G t * (-(X * X) - Y) := by
    rw [hX,Matrix.nonsing_inv_mul_cancel_left _ _ hd,add_mul,mul_assoc,mul_sub,
      mul_sub,mul_neg]
    abel
  rw [he, Matrix.nonsing_inv_mul_cancel_left _ _ hd, Matrix.trace_sub,Matrix.trace_neg] at hr
  exact hr

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
