module

public import TruthMines.Results.LacunarySeries.Directions
public import TruthMines.Results.LacunarySeries.Magnitude
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Expansions at a shared point

A series contributes to the direction at label `r` if it is on the
chosen ray and has `r` in its profile. The multiplier can depend on the
series even at the same label, because actual exponents can differ.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real MvPolynomial
open scoped Classical Topology

variable {K ι : Type} [Field K] [NumberField K] {S : Marks K} {s : Scale}
  {f : Frame S s} {σ : K →+* ℂ}

/-- A gap series with all coefficients one. -/
def gapValue (z : ℂ) (u : ℕ → ℕ) : ℂ := ∑' n, z ^ u n

/-- All labels of the family at this scale. -/
def labels (u : ι → ℕ → ℕ) (s : Scale) : Set ℝ := ⋃ i, profile (u i) s

theorem labels_discrete [Finite ι] {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
    (hu : ∀ i, Hadamard (u i) (ρ i)) (s : Scale) :
    DiscreteProfile (labels u s) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hr
    exact hi.1
  · intro a b ha
    unfold labels
    rw [Set.iUnion_inter]
    exact Set.finite_iUnion fun i => (((hu i).gaps s).window ha).1

variable {α β : K} {u : ℕ → ℕ} {ρ r : ℝ}

def component (s : Scale) (σ : K →+* ℂ) (β α : K) (u : ℕ → ℕ) (r : ℝ) : s.Residue :=
  if α = β ∧ r ∈ profile u s then
    s.red (residualPower s (σ β) r (exponent u s r)) else 0

theorem expand_component (hu : Hadamard u ρ) (hα : Supported S α)
    (h : ‖f.σ α‖ < 1) (hE : profile u s ⊆ f.E)
    (hV : f.V = vector S β) (he : f.factor = magnitude s (log ‖f.σ β‖))
    (hcone : α ≠ β → ‖vector S α‖ ≤ f.c * f.F (vector S α)) (a : ℝ) :
    ∃ P, Expands f a 1 (gapValue (f.σ α) u) P ∧
      (∀ᶠ k in (atTop : Filter ℝ),
        constantCoeff (P k) = algebraMap ℂ s.Residue (gapValue (f.σ α) u)) ∧
      ∀ r ∈ f.E, ∀ᶠ k in (atTop : Filter ℝ),
        pderiv r (P k) = C (component s f.σ β α u r) := by
  have hc : Small u (fun _ => (1 : K)) := by simp [Small]
  by_cases hβ : α = β
  · subst β
    have hz : f.σ α ≠ 0 := (map_ne_zero_iff f.σ f.σ.injective).mpr hα.ne
    have hex := expand_factored hu hα h hc hE hV (component s f.σ α α u) (by
      intro r hr
      refine ⟨_,residualPower_slow hz (normalized hr),by simp [component,hr],fun n => ?_⟩
      simp only [one_mul,map_pow,residualPower,he,div_mul_cancel₀ _ (magnitude_ne _ _ _ _)])
      (fun r _ hr => by simp [component,hr]) a
    simpa only [one_mul,map_pow,gapValue] using hex
  · have hex := (expand_other hu hα h hc (hcone hβ) 0 a).mono (show 0 ≤ (1 : ℕ) by decide)
    simp only [moment, weight, pow_zero, one_mul, map_pow] at hex
    exact ⟨_,hex,.of_forall fun _ => by simp [Scale.embed,gapValue],
      fun r _ => .of_forall fun _ => by simp [Scale.embed,component,hβ]⟩

end TruthMines.LacunarySeries
