module

public import TruthMines.SphericalSlicing.EvenEstimate

/-!
# Recovery of Lipschitz distance from hemisphere and wedge counts
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

local notation "S" => sphere (0 : E) 1
variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The one-Wasserstein distance for ambient Euclidean chord cost. -/
def chord (μ ν : Measure (S)) := transport μ ν (fun x => (x : E))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma chord_nonneg : 0 ≤ chord μ ν :=
  transport_nonneg μ ν (X := fun x => (x : E)) (by simp)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma chord_bound : chord μ ν ≤ 2 :=
  transport_bound μ ν (X := fun x => (x : E)) (by simp)

private lemma odd_estimate (f : Tests E) {n : ℕ} (hd : Module.finrank ℝ E = n+1)
    (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1) :
    ε^n * |gap μ ν (fun x => oddPart f x)| ≤
      loss n * ε * (ε^n + hemispheres μ ν (fun _ => 1)) := by
  have hb : Multiplier (E := E) (fun _ => 1) := ⟨measurable_const, by simp⟩
  have H := hb.odd_estimate μ ν (odd_test f) hd hn he hε
  simpa only [pair, one_mul, show ∀ x : (S), extendUnit (oddPart f) (x:E) = oddPart f x from
    fun _ => extend_unit _ (by simp)] using H

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma gap_parts (f : Tests E) :
    gap μ ν (fun x => f.val x) =
      gap μ ν (fun x => oddPart f x) + gap μ ν (fun x => evenPart f x) := by
  have ho (ρ : Measure (S)) [IsProbabilityMeasure ρ] :
      Integrable (fun x : S => oddPart f x) ρ :=
    int_bounded (by unfold oddPart; fun_prop) (K := 1)
      (fun x => (odd_bound f _).trans (by simp))
  have he (ρ : Measure (S)) [IsProbabilityMeasure ρ] :
      Integrable (fun x : S => evenPart f x) ρ :=
    int_bounded (by unfold evenPart; fun_prop) (K := 1)
      (fun x => (even_bound f _).trans (by simp))
  rw [← gap_add (ho μ) (ho ν) (he μ) (he ν)]
  exact gap_congr _ _ fun x => (parts_sum f x).symm

/-- All Borel laws, including singular laws, at every smoothing scale. -/
theorem reconstruction {n : ℕ} (hd : Module.finrank ℝ E = n+1)
    (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1) :
    ε^n * moment * chord μ ν ≤ loss n * ε *
      ((moment + meanRadius n) * ε^n + moment * hemispheres μ ν (fun _ => 1) + wedges μ ν) := by
  have hp := moment_pos
  rw [chord, ← le_div_iff₀' (by positivity)]
  apply transport_le
  intro f
  rw [le_div_iff₀' (by positivity), gap_parts]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (odd_estimate μ ν f hd hn he hε) hp.le,
    even_estimate μ ν f hd hn he hε]

end TruthMines.SphericalSlicing
