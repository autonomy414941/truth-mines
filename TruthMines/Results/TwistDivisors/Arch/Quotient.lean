module

public import TruthMines.Results.TwistDivisors.Arch.Frame

/-! # The reflected quotient and its decay on a positive vertical line -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar

variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h) (V : Profile)

def reflected (i : Twist) (z : ℂ) := F.phase i * A.side F V (dual i) (-z)
def quotient (i : Twist) (z : ℂ) := A.reflected F V i z / A.side F V i z
def jump (i : Twist) (z : ℂ) := log (1 + A.quotient F V i z)

include A in
lemma neg_strip {z : ℂ} (hz : |z.re| ≤ h) : lo < (-z).re :=
  A.strip (by rwa [neg_re,abs_neg])

lemma quotient_diff (i : Twist) {z : ℂ} (hz : |z.re| ≤ h) :
    DifferentiableAt ℂ (A.quotient F V i) z := by
  have hd : DifferentiableAt ℂ (A.reflected F V i) z :=
    ((A.side_diff F V (dual i) (A.neg_strip hz)).comp z differentiableAt_id.neg).const_mul _
  exact hd.div (A.side_diff F V i (A.strip hz)) (A.side_ne F V i (A.strip hz))

lemma quotient_conj (i : Twist) {z : ℂ} (hz : |z.re| ≤ h) :
    A.quotient F V (dual i) (conj z) = conj (A.quotient F V i z) := by
  rw [quotient, quotient, reflected, reflected, F.dual_phase, ← map_neg (starRingEnd ℂ),
    A.side_conj F V (dual i) (A.neg_strip hz), A.side_conj F V i (A.strip hz), map_div₀, map_mul]

lemma mirror_norm (i : Twist) {z : ℂ} (hz : |z.re| ≤ h) :
    ‖A.reflected F V i z‖ = ‖A.side F V i (pt (-z.re) z.im)‖ := by
  have hn : lo < (pt (-z.re) z.im).re := by
    rw [pt_re, ← neg_re]
    exact A.neg_strip hz
  have he : conj (pt (-z.re) z.im) = -z := by apply Complex.ext <;> simp
  rw [reflected, norm_mul, F.unit, one_mul, ← he, A.side_conj F V i hn, norm_conj]

lemma quotient_decay (i : Twist) {z : ℂ} (hz₀ : 0 ≤ z.re) (hz : z.re ≤ h) :
    ‖A.quotient F V i z‖ ≤ Real.exp (-(2*z.re) * (5/(4*h) * ℓ L i z.im)) := by
  have hs : |z.re| ≤ h := by rwa [abs_of_nonneg hz₀]
  rw [quotient, norm_div, div_le_iff₀ (norm_pos_iff.mpr (A.side_ne F V i (A.strip hs))),
    A.mirror_norm F V i hs]
  have he (y : ℝ) (hy : |y| ≤ h) : |(pt y z.im).re| ≤ h := by rwa [pt_re]
  have hd (y : ℝ) (hy : |y| ≤ h) : lo < (pt y z.im).re := A.strip (he y hy)
  have h₀ := horizontal hz₀ hz (t := z.im) (f := A.side F V i)
    (fun y hy => ⟨A.side_diff F V i (hd y hy), A.side_ne F V i (hd y hy)⟩)
    (B := 5/(4*h) * ℓ L i z.im) (fun y hy => by
      simpa only [pt_im] using A.side_slope F V i (he y hy))
  rwa [show pt z.re z.im = z from re_add_im z] at h₀

lemma quotient_lt (i : Twist) {z : ℂ} (hz₀ : 0 < z.re) (hz : z.re ≤ h) :
    ‖A.quotient F V i z‖ < 1 := by
  refine (A.quotient_decay F V i hz₀.le hz).trans_lt (Real.exp_lt_one_iff.mpr ?_)
  have hp := A.pos
  have hℓ := A.base.one i z.im
  exact mul_neg_of_neg_of_pos (by linarith) (by positivity)

lemma boundary_decay (i : Twist) (t : ℝ) :
    ‖A.quotient F V i (pt h t)‖ ≤ E L i t := by
  have h₀ := A.pos
  refine (A.quotient_decay F V i (by rw [pt_re]; exact h₀.le) (pt_re h t).le).trans_eq ?_
  rw [pt_re,pt_im,E]
  congr 1
  field_simp
  ring

lemma jump_diff (i : Twist) {z : ℂ} (hz₀ : 0 < z.re) (hz : z.re ≤ h) :
    DifferentiableAt ℂ (A.jump F V i) z :=
  (DifferentiableAt.const_add _ (A.quotient_diff F V i (by rwa [abs_of_pos hz₀]))).clog
    (LocalTheory.slit (A.quotient_lt F V i hz₀ hz))

lemma jump_conj (i : Twist) {z : ℂ} (hz₀ : 0 < z.re) (hz : z.re ≤ h) :
    A.jump F V (dual i) (conj z) = conj (A.jump F V i z) := by
  rw [jump, jump, A.quotient_conj F V i (by rwa [abs_of_pos hz₀]),
    ← log_conj _ (slitPlane_arg_ne_pi (LocalTheory.slit (A.quotient_lt F V i hz₀ hz))),
    map_add, map_one]

end TruthMines.Results.TwistDivisors.Boundary.System
