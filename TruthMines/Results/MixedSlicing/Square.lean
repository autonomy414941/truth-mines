module

public import TruthMines.Results.MixedSlicing.Power

/-!
# Lipschitz estimates in terms of directional square energy
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}

lemma wave_lip (s u t : ℝ) :
    ‖wave s t - wave u t‖ ≤ 2*π*|t| * |s-u| := by
  rw [wave_comm s t,wave_comm u t]
  exact lipschitz_of_gradient (wave_deriv t) (fun x => by
    rw [norm_mul,wave_unit,one_mul,freq_norm]) s u

lemma root_identity (hd : 1 ≤ d) (F G : 𝓢(Space d,ℂ)) (e : Space d) (t : ℝ) :
    ‖density F G e t‖ * |t| =
      √(rayPower (d+1) F e t) * √(rayPower (d-1) (𝓕 G) e t) := by
  rw [← Real.sqrt_mul (rayPower_nn ..),← Real.sqrt_sq (by positivity :
    0 ≤ ‖density F G e t‖ * |t|)]
  congr 1
  rw [density,norm_mul,weightedRay,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  unfold rayPower along
  rw [show |t|^(d+1) = |t|^(d-1) * |t|^2 by
    rw [← pow_add,show d-1+2 = d+1 by omega]]
  ring

lemma oscillating_difference (hd : 1 ≤ d) (F G : 𝓢(Space d,ℂ)) (e : Space d)
    (s u t : ℝ) :
    ‖density F G e t * wave s t - density F G e t * wave u t‖ ≤
      2*π*|s-u| * (√(rayPower (d+1) F e t) * √(rayPower (d-1) (𝓕 G) e t)) := by
  rw [← mul_sub,norm_mul,← root_identity hd]
  exact (mul_le_mul_of_nonneg_left (wave_lip s u t) (norm_nonneg _)).trans_eq (by ring)

lemma square_estimate (hd : 1 ≤ d) (F G : 𝓢(Space d,ℂ)) (he : ‖e‖ = 1) :
    LipschitzTest (beam F G e)
      (2*π * √(rayEnergy (d+1) F e) * √(rayEnergy (d-1) (𝓕 G) e)) := by
  obtain ⟨B,hB,h⟩ := density_bound F G
  have hf := h e he
  obtain ⟨hi,hj⟩ := roots (rayPower_nn (d+1) F e) (rayPower_nn (d-1) (𝓕 G) e)
    (rayPower_int _ _ he) (rayPower_int _ _ he)
  intro s u
  have hs := (hf.wave s).int.integrableOn (s := Set.Ioi (0 : ℝ))
  have hu := (hf.wave u).int.integrableOn (s := Set.Ioi (0 : ℝ))
  unfold beam osc
  rw [← integral_sub hs hu]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hs.sub hu).norm (hi.const_mul (2*π*|s-u|))
      (oscillating_difference hd F G e s u)).trans ?_)
  rw [integral_const_mul]
  unfold rayEnergy
  exact (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2*π*|s-u|)).trans_eq (by ring)

lemma square_lip (hd : 1 ≤ d) (F : 𝓢(Space d,ℂ)) :
    ∃ B, 0 ≤ B ∧ ∀ {e}, ‖e‖ = 1 → ∀ G : 𝓢(Space d,ℂ),
      LipschitzTest (beam F G e) (B * √(rayEnergy (d-1) (𝓕 G) e)) := by
  obtain ⟨C,h⟩ := rayEnergy_bound (d+1) F
  refine ⟨2*π*√C,by positivity,fun {e} he G s t =>
    (square_estimate hd F G he s t).trans ?_⟩
  gcongr
  exact h he

end TruthMines.MixedSlicing
