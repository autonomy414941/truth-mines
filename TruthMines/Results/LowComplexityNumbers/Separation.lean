module

public import TruthMines.Results.LowComplexityNumbers.Projection

/-!
# Separation with a fixed precision loss

At each elimination the two sets of finite-place rates can move
towards one another by at most d in the real range under test.
A gap larger than the total possible movement suffices.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable {P Q : ℝ → ℝ → Prop} {R D U r d : ℝ}

theorem Apart.widen (h : Apart P Q R (D+d)) :
    Apart (widened P U r d) (widened Q U r d) (R+U) D := by
  rintro a b c e ⟨i,j,h₁,h₂,h₃,h₄⟩ ⟨k,l,h₅,h₆,h₇,h₈⟩ ha hc
  have ht := h i j k l h₁ h₅ (by linarith) (by linarith)
  rw [lt_abs] at ht ⊢
  rcases ht with hh|hh
  · left; linarith
  · right; linarith

variable [Sampling] {w : Place ℚ}
  {H M S : ℝ}

theorem separation {A : Type} [Fintype A] {x : A → ℕ → ℚ} {P Q : ℝ → ℝ → Prop}
    {R : ℝ} {y z : Limit} (hH : 0 < H) (hh : Budget x H) (hM : H < realPlace.weight * M)
    (hS : 3 + H + 4 * Fintype.card A * H < realPlace.weight * (S-1))
    (hd : 0 ≤ d) (hd' : 8 * Fintype.card A * H + 2 < w.weight * d)
    (hy : Printed x w P y) (hz : Printed x w Q z)
    (hp : Apart P Q R (Fintype.card A * d)) (hs : Small (R-S) (y-z)) :
    Small (M+R) y := by
  by_cases hf : Free x
  · exact free_separation hH hh hM hS hf hy hz
      (fun a b c e ha hc hu hv => lt_of_le_of_lt (by positivity) (hp a b c e ha hc hu hv)) hs
  obtain ⟨i,q,r,hq,hn,hred⟩ := pivot w hH hh hd hd' hf
  let B := {j // j ≠ i}
  have hb : Fintype.card B < Fintype.card A := Fintype.card_subtype_lt (x := i) (by simp)
  have he : (Fintype.card B : ℝ) + 1 = Fintype.card A := by
    have hu : Fintype.card B = Fintype.card A - 1 :=
      (Fintype.card_subtype_compl (fun j => j = i)).trans (by rw [Fintype.card_subtype_eq])
    exact_mod_cast (show Fintype.card B + 1 = Fintype.card A by omega)
  have hm := hh.moderate hH
  let U := rate realPlace q
  have hs' : Small (R+U-S) (y * value q - z * value q) := by
    rw [← sub_mul,show R+U-S = R-S+U by ring]
    exact (shift_small hq hn (blocks.sub_mem (hy.block hm) (hz.block hm))).mpr hs
  have hp' : Apart P Q R (Fintype.card B * d + d) := by
    rwa [← add_one_mul,he]
  have hS' : 3 + H + 4 * Fintype.card B * H < realPlace.weight * (S-1) := by
    rw [← he] at hS
    linarith
  have hd'' : 8 * Fintype.card B * H + 2 < w.weight * d := by
    rw [← he] at hd'
    linarith
  have hr := separation hH (hh.omit i) hM hS' hd hd'' (hred P y hy) (hred Q z hz)
    hp'.widen hs'
  rw [← add_assoc] at hr
  exact (shift_small hq hn (hy.block hm)).mp hr
termination_by Fintype.card A
decreasing_by exact hb

end TruthMines.LowComplexityNumbers
