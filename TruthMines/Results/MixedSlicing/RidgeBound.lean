module

public import TruthMines.Results.MixedSlicing.Ridge
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform inverse-square decay from cancellation at the ray origin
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
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}

lemma osc_decay (hf : Damped f B) (hg : Damped g C) (hh : Damped h D)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hd : ∀ t, HasDerivAt f (g t) t)
    (he : ∀ t, HasDerivAt g (h t) t) (s : ℝ) :
    ‖osc f s‖ ≤ ((B + 2*C + D) * shadeMass) * shade s := by
  have ha := oscillation hf hg hf0 hd s
  have hb := oscillation hg hh hg0 he s
  have hπ : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  rw [shade,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖osc f s‖ * (1+2*π*|s|)^2 := by
      gcongr
      exact le_mul_of_one_le_left (abs_nonneg _) hπ
    _ = ‖osc f s‖ + 2*‖osc g s‖ + ‖osc h s‖ := by rw [← hb,← ha]; ring
    _ ≤ _ := by linarith [hf.osc s,hg.osc s,hh.osc s]

lemma ridgeGrad_bound (hd : 2 ≤ d) (F : 𝓢(Space d,ℂ)) :
    ∃ B, 0 ≤ B ∧ ∀ e, ‖e‖ = 1 → Damped (ridgeGrad F e) B := by
  obtain ⟨B,C,D,h⟩ := traces F d
  let A := bill d B C
  let T := bill d (bill (d-1) B C) (bill d C D)
  let K := (B+2*A+T)*shadeMass
  refine ⟨‖frequency 1‖ * |K|, by positivity, fun e he => ?_⟩
  obtain ⟨hB,hC,hD⟩ := h e he
  have h1 := hB.bound d le_rfl
  have h2 := hB.slope hC (le_refl d)
  have h3 := hB.second hC hD (le_refl d)
  have hf0 : weightedRay d (along F e) 0 = 0 := by
    simp [weightedRay,zero_pow (by omega : d ≠ 0)]
  have hg0 : slope d (along F e) (first F e) 0 = 0 := by
    simp [slope,weightedRay,zero_pow (by omega : d ≠ 0),zero_pow (by omega : d-1 ≠ 0)]
  refine ⟨ridgeGrad_cont he F,by positivity,fun s => ?_⟩
  rw [ridgeGrad,norm_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left (?_ : ‖osc _ s‖ ≤ |K| * shade s) (norm_nonneg _)
  exact (osc_decay h1 h2 h3 hf0 hg0
    (fun t => power_deriv (along_deriv F e t) d)
    (fun t => slope_deriv (along_deriv F e t) (first_deriv F e t) d) s).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (shade_pos s).le)

lemma shade_le (x : ℝ) : shade x ≤ 1 := by
  unfold shade
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg x)))

lemma Damped.uniform (hf : Damped f B) (t : ℝ) : ‖f t‖ ≤ B :=
  (hf.bound t).trans (mul_le_of_le_one_right hf.nn (shade_le t))

end TruthMines.MixedSlicing
