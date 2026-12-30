module

public import TruthMines.Results.LacunarySeries.Resonance.LinearExpansion
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Directions of series with polynomial weights

At each label the sampling filter selects one polynomial from the
finite alphabet. Thus the direction is a normalized power times the
polynomial evaluated at the actual exponent.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

open MvPolynomial

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {s : Scale}
  {f : Frame S s} {α β : K} {u : ℕ → ℕ} {a ρ r : ℝ} {q : ℕ → Weight}

private theorem expanding_piece (hu : Hadamard u ρ) (hα : Supported S α)
    (h : ‖f.σ α‖ < 1) (hE : profile u s ⊆ f.E)
    (hV : f.V = vector S β) (he : f.factor = magnitude s (log ‖f.σ β‖))
    (hcone : α ≠ β → ‖vector S α‖ ≤ f.c * f.F (vector S α)) (a : ℝ)
    {c : ℕ → K} (hc : Small u c) (hb : ∀ k, c k = 0 ∨ c k = 1) (l : ℕ) :
    Expanding f a β α u (fun k => f.σ (weight u c l k)) := by
  let b (k : ℕ) := f.σ (weight u c l k)
  have hz : f.σ α ≠ 0 := (map_ne_zero_iff f.σ f.σ.injective).mpr hα.ne
  have hs (r : ℝ) (hr : r ∈ profile u s) : Slow s (residual s (f.σ α) u b r) := by
    have hc' : Slow s (fun n => f.σ (c (index u s r n))) := by
      refine slow_of_bounded (C := 1) (.of_forall fun n => ?_)
      rcases hb (index u s r n) with he' | he' <;> simp [he']
    refine (residualPower_slow hz (normalized hr)).mul ?_
    simpa only [b,weight,map_mul,map_pow,map_natCast,exponent,Pi.mul_def,Pi.pow_def] using
      ((slow_exponent hr).pow l).mul hc'
  refine ⟨(hc.weight hu l).summable hu _ h, fun h r hr => h ▸ hs r hr,?_⟩
  by_cases hβ : α = β
  · subst β
    have hex := expand_factored hu hα h (hc.weight hu l) hE hV (symbol s f.σ α α u b) (by
      intro r hr
      refine ⟨_,hs r hr,by simp [symbol,hr],fun n => ?_⟩
      simp only [map_mul,map_pow,residual,Pi.mul_apply,residualPower,he,b,exponent]
      rw [mul_right_comm,div_mul_cancel₀ _ (magnitude_ne _ _ _ _),mul_comm])
      (fun r _ hr => by simp [symbol,hr]) a
    simpa only [map_mul,map_pow,b,value] using hex
  · have hex := (expand_other hu hα h hc (hcone hβ) l a).mono (show 0 ≤ (1 : ℕ) by decide)
    simp only [moment,map_mul,map_pow] at hex
    exact ⟨_,hex,.of_forall fun _ => by simp [Scale.embed,value],
      fun r _ => .of_forall fun _ => by simp [Scale.embed,symbol,hβ]⟩

theorem expanding_digits (hu : Hadamard u ρ) (hα : Supported S α)
    (h : ‖f.σ α‖ < 1) (hE : profile u s ⊆ f.E)
    (hV : f.V = vector S β) (he : f.factor = magnitude s (log ‖f.σ β‖))
    (hcone : α ≠ β → ‖vector S α‖ ≤ f.c * f.F (vector S α)) (ha : 0 ≤ a)
    (hq : (Set.range q).Finite) :
    Expanding f a β α u (fun k => (digits u q k : ℂ)) :=
  colors f.σ u hq (fun _ _ => Expanding.add) (fun _ hc hb l d =>
    Expanding.mul ha d (expanding_piece hu hα h hE hV he hcone a hc hb l))

/-- Polynomial selected by the sampling filter at this label. -/
def selected (s : Scale) (r : ℝ) (u : ℕ → ℕ) (q : ℕ → Weight) : Weight :=
  if h : (Set.range q).Finite then (sample_exists q h s (index u s r)).choose else 0

theorem selected_spec (s : Scale) (r : ℝ) (u : ℕ → ℕ) (hq : (Set.range q).Finite) :
    selected s r u q ∈ Set.range q ∧
      ∀ᶠ n in s.along, q (index u s r n) = selected s r u q := by
  simpa only [selected,dite_eq_left hq] using (sample_exists q hq s (index u s r)).choose_spec

theorem Expanding.direction (hx : Expanding f a β α u (fun k => (digits u q k : ℂ)))
    (hz : f.σ β ≠ 0) (hq : (Set.range q).Finite) (h : α = β) (hr : r ∈ profile u s) :
    symbol s f.σ β α u (fun k => (digits u q k : ℂ)) r =
      s.red (multiplier s (f.σ β) r (exponent u s r) (selected s r u q)) := by
  rw [symbol,ite_eq_left ⟨h,hr⟩]
  refine Scale.red_congr (hx.slow h r hr)
    ((residualPower_slow hz (normalized hr)).mul (slow_factor _ (slow_exponent hr))) ?_
  filter_upwards [(selected_spec s r u hq).2] with n hn
  simp only [residual,multiplier,Pi.mul_apply,digits,hn]
  rfl

end TruthMines.LacunarySeries.Resonance
