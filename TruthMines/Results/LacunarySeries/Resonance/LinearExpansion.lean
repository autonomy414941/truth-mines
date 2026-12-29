module

public import TruthMines.Results.LacunarySeries.Resonance.Colors

/-!
# Linear expansions for weights from the period field

The colored pieces have algebraic coefficients in a number field before
multiplication by a constant period. The sum and scalar rules let us
assemble their expansions while retaining the direction at each label.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

open MvPolynomial

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {s : Scale}
  {f : Frame S s} {α β : K} {u : ℕ → ℕ} {a : ℝ} {b c : ℕ → ℂ}

def residual (s : Scale) (z : ℂ) (u : ℕ → ℕ) (b : ℕ → ℂ) (r : ℝ) : ℕ → ℂ :=
  residualPower s z r (exponent u s r) * fun n => b (index u s r n)

def symbol (s : Scale) (σ : K →+* ℂ) (β α : K) (u : ℕ → ℕ) (b : ℕ → ℂ)
    (r : ℝ) : s.Residue :=
  if α = β ∧ r ∈ profile u s then s.red (residual s (σ β) u b r) else 0

def value (z : ℂ) (u : ℕ → ℕ) (b : ℕ → ℂ) := ∑' k, b k * z ^ u k

structure Expanding (f : Frame S s) (a : ℝ) (β α : K) (u : ℕ → ℕ) (b : ℕ → ℂ) : Prop where
  summable : Summable (fun k => b k * (f.σ α) ^ u k)
  slow : α = β → ∀ r ∈ profile u s, Slow s (residual s (f.σ β) u b r)
  expands : ∃ P, Expands f a 1 (value (f.σ α) u b) P ∧
    (∀ᶠ k in (atTop : Filter ℝ),
      constantCoeff (P k) = algebraMap ℂ s.Residue (value (f.σ α) u b)) ∧
    ∀ r ∈ f.E, ∀ᶠ k in (atTop : Filter ℝ), pderiv r (P k) = C (symbol s f.σ β α u b r)

namespace Expanding

theorem add (hb : Expanding f a β α u b) (hc : Expanding f a β α u c) :
    Expanding f a β α u (b+c) := by
  have he : value (f.σ α) u (b+c) = value (f.σ α) u b + value (f.σ α) u c := by
    simp only [value,Pi.add_apply,add_mul,hb.summable.tsum_add hc.summable]
  have hr (r : ℝ) : residual s (f.σ β) u (b+c) r =
      residual s (f.σ β) u b r + residual s (f.σ β) u c r := by
    funext n
    exact mul_add _ _ _
  have hs (r : ℝ) : symbol s f.σ β α u (b+c) r =
      symbol s f.σ β α u b r + symbol s f.σ β α u c r := by
    unfold symbol
    split
    · rename_i h
      rw [hr,Scale.red_add (hb.slow h.1 _ h.2) (hc.slow h.1 _ h.2)]
    · simp
  refine ⟨?_,?_,?_⟩
  · simpa only [Pi.add_apply,add_mul] using hb.summable.add hc.summable
  · intro h r hr'
    rw [hr]
    exact (hb.slow h r hr').add (hc.slow h r hr')
  · obtain ⟨P,hP,h₀,h₁⟩ := hb.expands
    obtain ⟨Q,hQ,k₀,k₁⟩ := hc.expands
    rw [he]
    refine ⟨_,hP.add hQ,?_,?_⟩
    · filter_upwards [h₀,k₀] with k hp hq
      rw [map_add,hp,hq,map_add]
    · intro r hr'
      filter_upwards [h₁ r hr',k₁ r hr'] with k hp hq
      rw [map_add,hp,hq,hs,map_add]

theorem mul (ha : 0 ≤ a) (d : PeriodComplex) (hb : Expanding f a β α u b) :
    Expanding f a β α u (fun k => (d : ℂ) * b k) := by
  let c (k : ℕ) := (d : ℂ) * b k
  have he : value (f.σ α) u c = (d : ℂ) * value (f.σ α) u b := by
    simp only [value,c,mul_assoc,tsum_mul_left]
  have hr (r : ℝ) : residual s (f.σ β) u c r =
      (fun _ => (d : ℂ)) * residual s (f.σ β) u b r := by
    funext n
    exact mul_left_comm _ _ _
  have hs (r : ℝ) : symbol s f.σ β α u c r =
      algebraMap ℂ s.Residue (d : ℂ) * symbol s f.σ β α u b r := by
    unfold symbol
    split
    · rename_i h
      rw [hr,Scale.red_mul (slow_const _ _) (hb.slow h.1 _ h.2),Scale.red_const]
    · simp
  change Expanding _ _ _ _ _ c
  refine ⟨?_,?_,?_⟩
  · simpa only [c,mul_assoc] using hb.summable.mul_left (d : ℂ)
  · intro h r hr'
    rw [hr]
    exact (slow_const _ _).mul (hb.slow h r hr')
  · obtain ⟨P,hP,h₀,h₁⟩ := hb.expands
    rw [he]
    refine ⟨_,(Expands.period f a d.property).mul hP ha,?_,?_⟩
    · filter_upwards [h₀] with k hp
      simp only [Scale.embed,RingHom.comp_apply,map_mul,constantCoeff_C,hp]
    · intro r hr'
      filter_upwards [h₁ r hr'] with k hp
      simp only [Scale.embed,RingHom.comp_apply,pderiv_C_mul,hp,hs,map_mul]

end Expanding

end TruthMines.LacunarySeries.Resonance
