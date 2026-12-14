module

public import TruthMines.LacunarySeries.Directions
public import TruthMines.LacunarySeries.Magnitude

/-!
# Expansions at a shared point

A series contributes to the direction at label `r` if it is on the
chosen ray and has `r` in its profile. The multiplier can depend on the
series even at the same label, because actual exponents can differ.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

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

private theorem on_ray (hα : Supported S α) (hr : r ∈ profile u s)
    (hE : profile u s ⊆ f.E) (hV : f.V = vector S α)
    (he : f.factor = magnitude s (log ‖f.σ α‖)) :
    ∃ z : Piece f, z.t = middle hα (fun _ => 1) hr ∧ z.labels.card ≤ 1 ∧
      z.symbol = C (component s f.σ α α u r) * X r := by
  let t := middle hα (fun _ => 1) hr
  let a := residualPower s (f.σ α) r (exponent u s r)
  have hz : f.σ α ≠ 0 := (map_ne_zero_of_mem_nonZeroDivisors f.σ f.σ.injective
    (mem_nonZeroDivisors_of_ne_zero hα.ne))
  have hw : t.w = ({r} : Multiset ℝ).sum • f.V := by rw [Multiset.sum_singleton, hV]; rfl
  have ha (n : ℕ) : t.value f.σ n = a n * f.common {r} n := by
    rw [middle_value, one_mul, map_pow]
    simp only [a, residualPower, Frame.common, Multiset.map_singleton, Multiset.prod_singleton,
      he, div_mul_cancel₀ _ (magnitude_ne _ _ _ _)]
  let z : Piece f := {
    t := t
    labels := {r}
    mem := by simpa using hE hr
    a := a
    slow := residualPower_slow hz (normalized hr)
    eq := ha
    cone := by simp [hw,f.kills]
    visible := fun _ => hw
  }
  refine ⟨z, rfl, by simp [z], ?_⟩
  change monomial ({r} : Multiset ℝ).toFinsupp (s.red a) = _
  rw [Multiset.toFinsupp_singleton]
  simpa [component, hr, a] using
    (C_mul_X_pow_eq_monomial (a := s.red a) (n := 1) (s := r)).symm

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
    have hex := expand_series (D := 1) (L := fun r => C (component s f.σ α α u r) * X r)
      hu hα h hc (fun _ hr => on_ray hα hr hE hV he) a
    simp only [one_mul, map_pow] at hex
    refine ⟨_,hex,.of_forall fun _ => by simp [Scale.embed,gapValue],?_⟩
    intro r _
    by_cases hr : r ∈ profile u s
    · filter_upwards [(hu.gaps s).covers hr] with k hk
      simp only [Scale.embed, RingHom.comp_apply, map_add, pderiv_C, zero_add, map_sum, pderiv_C_mul]
      rw [Finset.sum_eq_single_of_mem r hk]
      · simp
      · intro t _ ht
        rw [pderiv_X_of_ne ht,mul_zero]
    · refine .of_forall fun k => ?_
      simp only [Scale.embed, RingHom.comp_apply, map_add, pderiv_C, zero_add, map_sum, pderiv_C_mul]
      rw [Finset.sum_eq_zero]
      · simp [component,hr]
      · exact fun t ht => by
          have hne : t ≠ r := fun heq => hr (heq ▸ (((hu.gaps s).mem_band _ _).mp ht).1)
          rw [pderiv_X_of_ne hne,mul_zero]
  · have hex := (expand_other hu hα h hc (hcone hβ) 0 a).mono (show 0 ≤ (1 : ℕ) by decide)
    simp only [moment, weight, pow_zero, one_mul, map_pow] at hex
    exact ⟨_,hex,.of_forall fun _ => by simp [Scale.embed,gapValue],
      fun r _ => .of_forall fun _ => by simp [Scale.embed,component,hβ]⟩

end TruthMines.LacunarySeries
